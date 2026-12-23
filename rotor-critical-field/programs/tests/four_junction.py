# Fourth set (version 2), floating point: Theorem 2.2.  (a) the reflection inequality ln Z(h+) + ln Z(h-) - 2 ln Z(h) >= 0 to second order in h, exact Duhamel functions, ring of 4, charges cut at 2, with
# controls; (b) the pointer protocol as matrices; (c) the bound against exact energies on the ring.  below 150 MB, about 30 seconds
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
C1 = 2*np.eye(4)-np.roll(np.eye(4), 1, 0)-np.roll(np.eye(4), -1, 0); C2 = np.eye(4)-np.roll(np.eye(4), 2, 0)      # neighbours; next-nearest neighbours
def operators(N):
    m = 2*N+1; one = sp.identity(m, format='csr'); up = sp.diags([np.ones(m-1)], [-1], format='csr')
    def at(x):
        r = sp.identity(1, format='csr')
        for k in range(4): r = sp.kron(r, up if k == x else one, format='csr')
        return r
    return [at(x) for x in range(4)], np.array(list(itertools.product(np.arange(-N, N+1.), repeat=4)))
def ham(Cm, J, A, u, n):
    U = np.linalg.inv(Cm); H = sp.diags(.5*np.einsum('ij,jk,ik->i', n, U, n)).tocsr().astype(complex)
    for x in range(4): k = np.exp(1j*A[x])*(u[x].getH()@u[(x+1) % 4]); H = H-J/2*(k+k.getH())
    return H, U
u2, n2 = operators(2)
def reflection(Cm, J, beta):
    H, U = ham(Cm, J, np.zeros(4), u2, n2); E, V = np.linalg.eigh(H.toarray().real); E = E-E[0]; w = np.exp(-beta*E); d = E[:, None]-E[None]
    with np.errstate(all='ignore'): K = np.where(abs(d) < 1e-9, beta*(w[:, None]+w[None])/2, (w[None]-w[:, None])/d)/w.sum()
    F = [V.T@(J/2*((g+g.T)@V)) for g in ((u2[x]-u2[(x+1) % 4]).real for x in range(4))]; q = np.array([[(a*b*K).sum() for b in F] for a in F])*beta/2-beta*J/2*np.eye(4)
    P, Q = np.zeros((4, 4)), np.zeros((4, 4)); P[0, 0] = 1; P[2, 0] = -1; Q[0, 2] = -1; Q[2, 2] = 1; m = P.T@q@P+Q.T@q@Q-2*q; return np.linalg.eigvalsh((m+m.T)/2)[0]
SET = ((.3, 2.), (1., 1.), (1., 4.), (3., 2.)); good = [reflection(a*np.eye(4)+c*C1, J, b) for a, c in ((.5, 0), (.05, .5), (.2, 3), (.02, 1)) for J, b in SET]
print('REFLECTION cases %d smallest eigenvalue %.0e' % (len(good), min(good)))
print('REFLECTION_CONTROLS next-nearest neighbours %.2f negative coupling %.2f' % (min(reflection(a*np.eye(4)+c*C2, J, b) for a, c in ((.2, 3), (.05, 1)) for J, b in SET), min(reflection(a*np.eye(4)+c*C1, J, b) for a, c in ((1, -.24), (4, -.9)) for J, b in SET)))
def protocol(L, k, steps):
    rng = np.random.default_rng(k); V = L*L; idx = np.arange(V).reshape(L, L); b = 2*np.pi*k/V; D = np.zeros((V, V), complex)
    for i in range(L):
        for j in range(L):
            for i2, j2, a in (((i+1) % L, j, -b*L*j if i == L-1 else 0.), (i, (j+1) % L, b*i)): x, y = idx[i, j], idx[i2, j2]; z = np.exp(1j*a); D[x, x] += 1; D[y, y] += 1; D[x, y] -= z; D[y, x] -= z.conjugate()
    P = D+.02*np.eye(V); w = rng.random(V)+.05; q = np.sqrt(w); W = w/np.linalg.eigvalsh(q[:, None]*np.linalg.inv(D)*q[None]).max(); s, dt = .9, W.max()/steps; G = np.eye(V, dtype=complex); K = 0*G; S = 0*G; info = np.zeros(V); X = np.zeros(V); noise = 0.
    f = lambda v, r: .5*np.linalg.solve(P, np.linalg.inv(v.conj().T)*r[None])
    for i in range(steps):
        t = (i+.5)*dt; r = s*(W > t); g = 1+.5*np.sin(5*t); T = f(G-.5*dt*f(G, r), r); on = r > 0; noise += dt*np.sum(r*np.linalg.inv(P-np.diag(X+.5*dt*r)).diagonal().real)/(4*g); S += dt*(T[:, on]/(g*r[on]))@T[:, on].conj().T; info += dt*g*r; K = K+dt*T; G = G-dt*T; X += dt*r
    N = K.conj().T@np.linalg.solve(S+1e-10*np.eye(V), K); low = lambda c: np.linalg.eigvalsh(c*np.diag(info)-N)[0]
    return abs(G.conj().T@P@G-P+np.diag(X)).max(), abs(np.trace(P@S).real/noise-1), low(1), low(.9)
r = [protocol(6, k, 800) for k in (1, 2)]; print('PROTOCOL error of V*PV %.0e of the noise %.0e smallest eigenvalue of the information bound %.0e control 0.9 %.3f' % (max(x[0] for x in r), max(x[1] for x in r), min(x[2] for x in r), max(x[3] for x in r)))
u3, n3 = operators(3); low = lambda H: sl.eigsh(H, k=1, which='SA', tol=1e-9)[0][0]; ratio, cases = [], 0
for a, c in ((.12, .25), (.05, .4), (1., 0.), (1., 1.5)):
    Cm = a*np.eye(4)+c*C1; H0, U = ham(Cm, 1., np.zeros(4), u3, n3); E0 = low(H0); rho = U[0, 0]/2
    for flux in (np.pi, 2., 1.):
        A = np.full(4, flux/4); D = 2*np.eye(4, dtype=complex)
        for x in range(4): D[x, (x+1) % 4] -= np.exp(1j*A[x]); D[(x+1) % 4, x] -= np.exp(-1j*A[x])
        w = np.linalg.eigvalsh(D)[0]*np.array([1., .9, 1., .9]); T = 400; val = 0.
        for t in (np.arange(T)+.5)*w.max()/T: R = np.linalg.inv(D-np.diag(.98*np.minimum(w, t))).diagonal().real; val += .98*np.sum((w > t)*np.clip(1-np.sqrt(rho*R), 0, None))*w.max()/T
        cases += 1; ratio.append(val/2/(low(ham(Cm, 1., A, u3, n3)[0])-E0))
print('RING cases %d of them with a positive bound %d largest bound/exact energy %.2f' % (cases, sum(x > 0 for x in ratio), max(ratio))); print('RESULT four_junction done')

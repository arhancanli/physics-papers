"""Set two, program 2 (written separately from set one). Floating point, no part of a proof.
(1) Theorem 2.1 on the cube, K4, C5 and the 3x3 torus: exact m, eps <= bound of Lemma 4.1 (4 for each bond, written for the number of
    neighbours of the graph), smallest margin over all states w by a see-saw (the left side minus the right side is concave in w).
(2) Lemma 5.1 on the cube with two disjoint operations: the identities, the cost, and the chain of inequalities, by a sum over a grid of results.
(3) Fields on the 4x3 torus: the ratio M(A)/(E(A)-E(0)+sum B^2+1/V)."""
import resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def lows(V):
    lo = sp.csr_matrix(np.array([[0, 1.], [0, 0]])); return [sp.kron(sp.kron(sp.identity(2**k), lo), sp.identity(2**(V-k-1)), format='csr') for k in range(V)]
cube = [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1]
def torus(a, b): return [(i*b+j, ((i+1) % a)*b+j) for i in range(a) for j in range(b) if a > 2 or i == 0]+[(i*b+j, i*b+(j+1) % b) for i in range(a) for j in range(b) if b > 2 or j == 0]
def low(A):
    if A.shape[0] <= 520:
        w, v = np.linalg.eigh(A.toarray() if sp.issparse(A) else A); return w[0], v[:, 0]
    w, v = sla.eigsh(A, k=1, which='SA', tol=1e-10, v0=1+np.sin(1.+np.arange(A.shape[0]))); return w[0], v[:, 0]
class Model:
    def __init__(s, V, B):
        s.V, s.B = V, B; s.S = lows(V); s.n = [x.T@x for x in s.S]; s.N = sum(s.n); s.hop = [(s.S[x].T@s.S[y]).tocsr() for x, y in B]
    def H(s, mu, A):
        X = sum(np.exp(1j*a)*h for a, h in zip(A, s.hop)); return -(X+X.conj().T)-mu*s.N
    def ref(s, mu):
        V = s.V; H = s.H(mu, np.zeros(len(s.B))).real.tocsr(); d = s.N.diagonal().round().astype(int); best = None
        for N in range(1, V):
            i = np.where(d == N)[0]; w, v = np.linalg.eigh(H[i][:, i].toarray()) if len(i) <= 600 else sla.eigsh(H[i][:, i], k=1, which='SA')
            if best is None or w[0] < best[0]-1e-12: best = (w[0], N, i, v[:, 0])
        E0, N, i, v = best; psi = np.zeros(2**V); psi[i] = v; S0 = sum(s.S)/np.sqrt(V); p = S0@psi; a0 = p@p; q = p/np.sqrt(a0)
        eps = (q@(H@q)-E0)/2; m = np.sqrt(a0/V)/2; phi = (psi+q)/np.sqrt(2)
        assert max(abs(phi@(x@phi)-m) for x in s.S) < 1e-8 and eps > -1e-9
        return E0, N, a0, m, eps
def D(B, A, v): return np.array([v[x]-np.exp(1j*a)*v[y] for (x, y), a in zip(B, A)])
def margin(M, mu, A, E0, lam, eps, starts, its, rng):   # smallest w(H)-E0+eps-lam |D_A w(S)|^2 found
    H = M.H(mu, A); mn = 9
    for r in range(starts):
        b = (rng.normal(size=len(A))+1j*rng.normal(size=len(A)))*rng.choice([.3, 1, 3])
        for it in range(its):
            X = sum(np.conj(bb)*(M.S[x]-np.exp(1j*a)*M.S[y]) for bb, (x, y), a in zip(b, M.B, A))
            _, w = low((H-lam*(X+X.conj().T)).tocsr()); b = D(M.B, A, np.array([np.vdot(w, s@w) for s in M.S]))
        mn = min(mn, np.vdot(w, H@w).real-E0+eps-lam*(np.abs(b)**2).sum())
    return mn
def Mdual(V, B, A, reps, rng):   # M(A) = min over unit vectors psi_x of sum |psi_x-e^{iA}psi_y|^2 (dual problem)
    best = 9e9; nb = [[] for _ in range(V)]
    for (x, y), a in zip(B, A): nb[x].append((y, np.exp(1j*a))); nb[y].append((x, np.exp(-1j*a)))
    for r in range(reps):
        p = rng.normal(size=(V, 6))+1j*rng.normal(size=(V, 6)); p /= np.linalg.norm(p, axis=1)[:, None]
        for it in range(1500):
            for x in range(V):
                q = sum(u*p[y] for y, u in nb[x]); nn = np.linalg.norm(q); p[x] = q/nn if nn > 1e-13 else p[x]
        best = min(best, sum(np.linalg.norm(p[x]-np.exp(1j*a)*p[y])**2 for (x, y), a in zip(B, A)))
    return best
def main():
    rng = np.random.default_rng(5); t0 = time.time(); good = True; allmin = 9
    for name, V, B in (('cube', 8, cube), ('K4', 4, [(i, j) for i in range(4) for j in range(i)]), ('C5', 5, [(i, (i+1) % 5) for i in range(5)]), ('3x3', 9, torus(3, 3))):
        M = Model(V, B); z = 2*len(B)/V
        for mu in (0, .6*z, -.9*z):
            E0, N, a0, m, eps = M.ref(mu); mn = 9; bnd = ((z/2)*4+abs(mu))/(2*a0)
            for r in range(2 if V == 9 else 5):
                A = rng.uniform(-np.pi, np.pi, len(B))*rng.choice([.1, .5, 1]) if r else np.zeros(len(B)); mn = min(mn, margin(M, mu, A, E0, m*m/2, eps, 2, 15 if V == 9 else 30, rng))
            good &= eps <= bnd and mn > -1e-7; allmin = min(allmin, mn-eps)
            print(f'(1) {name:4s} mu={mu:+.2f} N={N} a_0={a0:.3f} m={m:.3f} eps={eps:.3f} <= {bnd:.3f}; smallest margin {mn:+.4f}, without eps {mn-eps:+.1e}', flush=True)
    M = Model(8, cube); idmax = 0; chain = True
    for t in range(4):
        mu = rng.uniform(-2, 2); A = rng.uniform(-1, 1, 12)*(t+1)/2; H = M.H(mu, A); E0, N, a0, m, eps = M.ref(mu); d = M.N.diagonal().round().astype(int); cand = []
        for n in range(9):
            i = np.where(d == n)[0]; w_, v_ = np.linalg.eigh(H[i][:, i].toarray()); cand.append((w_[0], n, i, v_[:, 0]))
        EA, n, i, v0 = min(cand, key=lambda c: c[0]); w = np.zeros(256, complex); w[i] = v0; R = [[0, 1, 2, 3], [4, 5, 6, 7]]; op = []
        for r in R:
            f = (rng.normal(size=4)+1j*rng.normal(size=4))*.3; P = sum(ff*M.S[x] for ff, x in zip(f, r)); P = (P+P.conj().T).toarray(); e, u = np.linalg.eigh(P); op.append((f, P, e, u, rng.uniform(.6, 1.5)))
        def nodes(o): L = max(abs(o[2]))+9*o[4]; z = np.linspace(-L, L, 61); return z, z[1]-z[0]
        z1, h1 = nodes(op[0]); z2g, h2 = nodes(op[1]); k = lambda o, z: (o[3]*(((2*np.pi*o[4]**2)**-.25)*np.exp(-(z-o[2])**2/4/o[4]**2)))@o[3].conj().T
        K2 = [k(op[1], z) for z in z2g]; meanE = gr = tot = 0; psi = np.zeros((2, 8), complex); z2 = np.zeros(2)
        for a, z in enumerate(z1):
            y = k(op[0], z)@w
            for b, zz in enumerate(z2g):
                x = K2[b]@y; p = np.vdot(x, x).real
                if p < 1e-14: continue
                q = p*h1*h2; tot += q; meanE += np.vdot(x, H@x).real*h1*h2; v = np.array([np.vdot(x, s@x) for s in M.S])/p
                gr += q*(np.abs(D(cube, A, v))**2).sum(); psi[0] += q*z*v; psi[1] += q*zz*v; z2 += q*np.array([z*z, zz*zz])
        cost = sum((3+abs(mu)/2)*(np.abs(o[0])**2).sum()/o[4]**2 for o in op); lhs = EA+cost-E0+eps; err = abs(tot-1); g = 0   # 3 neighbours: 3 in the place of 6
        for j, (f, P, e, u, s) in enumerate(op):
            ker = np.exp(-(e[:, None]-e[None])**2/8/s**2)
            for x in R[j]:
                Q = u@((u.conj().T@M.S[x].toarray()@u)*ker)@u.conj().T; err = max(err, abs(np.vdot(w, (P@Q+Q@P)@w)/2-psi[j, x]))
            wp = np.vdot(w, P@P@w).real+s*s; err = max(err, abs(wp-z2[j])); dd = D(cube, A, psi[j]); g += m*m/2/wp*sum(abs(dd[b])**2 for b, (x, y) in enumerate(cube) if x in R[j] and y in R[j])
        c = meanE-EA <= cost+1e-9 and lhs >= m*m/2*gr-1e-9 >= g-2e-9; chain &= c; idmax = max(idmax, err)
        print(f'(2) mu={mu:+.2f}: identities to {err:.1e}; energy rise {meanE-EA:.4f} <= cost {cost:.4f}; {lhs:.4f} >= {m*m/2*gr:.4f} >= {g:.4f}: {c}', flush=True)
    V, B = 12, torus(4, 3); M = Model(V, B); idx = {}; big = 0
    for b, (x, y) in enumerate(B): idx[(x, y)] = (b, 1); idx[(y, x)] = (b, -1)
    s = lambda i, j: (i % 4)*3+j % 3
    def curl(A):
        g = lambda x, y: idx[(x, y)][1]*A[idx[(x, y)][0]]
        return np.array([(g(s(i, j), s(i+1, j))+g(s(i+1, j), s(i+1, j+1))+g(s(i+1, j+1), s(i, j+1))+g(s(i, j+1), s(i, j))+np.pi) % (2*np.pi)-np.pi for i in range(4) for j in range(3)])
    def field(kind):
        A = np.zeros(len(B))
        for i in {'twist pi': range(4), 'one cut': (0,), 'two cuts': (0, 2)}.get(kind, ()):
            for j in range(3): b, q = idx[(s(i, j), s(i+1, j))]; A[b] = q*(np.pi/4 if kind == 'twist pi' else 2*np.pi*j/3)
        return rng.normal(size=len(B))*.2 if kind == 'weak random' else rng.uniform(-np.pi, np.pi, len(B)) if kind == 'strong random' else A
    for mu in (0, 2.):
        e00 = low(M.H(mu, np.zeros(len(B))).tocsr())[0]
        for kd in ('twist pi', 'one cut', 'two cuts', 'weak random', 'strong random'):
            A = field(kd); e = low(M.H(mu, A).tocsr())[0]; BB = (curl(A)**2).sum(); mm = Mdual(V, B, A, 3, rng); ra = mm/(e-e00+BB+1/V); big = max(big, ra); good &= e >= e00-1e-9
            print(f'(3) mu={mu:.0f} {kd:13s} M(A)={mm:7.3f} E(A)-E(0)={e-e00:6.3f} sum B^2={BB:7.3f} flux/2pi={curl(A).sum()/2/np.pi:+.0f} ratio={ra:.3f}', flush=True)
    print(f'VALUE margin_without_eps {allmin:.2e}\nVALUE identities {idmax:.2e}\nVALUE ratio {big:.4f}')
    ok = good and chain and idmax < 1e-8
    print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
if __name__ == '__main__': main()

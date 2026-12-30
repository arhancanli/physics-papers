"""Certified upper bound of the energy per site with repulsion (Section 9.2 of the paper).
A block of 6000 sites and 6000 bonds carries a matrix product state of electrons (spin form) and oscillators (at most npn-1 quanta above a displaced vacuum).
The tensors are found by imaginary time evolution (a heuristic); every choice of tensors gives a valid upper bound.
    trial_state.py states.txt FILE.in [identifier ...]
For every input line with u > 0 the state is made again from the start values in states.txt, its energy is bounded with all rounding errors,
and the bound must not be larger than the coefficients in the input line (which contain a reserve of 1e-6)."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss

Sp = np.array([[0, 0], [1, 0.]]); I2 = np.eye(2)
OPS = [np.kron(Sp, I2), np.kron(Sp.T, I2), np.kron(I2, Sp), np.kron(I2, Sp.T)]; DAG = [1, 0, 3, 2]
sg = np.diag([-1, 1.]); DD = np.kron(sg, sg)/4                    # (n_1 - 1/2)(n_2 - 1/2)
C4 = sum(np.kron(OPS[k], OPS[DAG[k]]) for k in range(4))          # hop operator of one bond

def gate(X, a, u, nu, npn, tau):
    """exp(-tau h) for one bond: site, oscillator, site"""
    b = np.diag(np.sqrt(np.arange(1, npn)), 1); q = b+b.T; nb = b.T@b; I4 = np.eye(4); Ip = np.eye(npn); s = np.sqrt(nu)
    P = nu*nb+s*(X-a)*q+(X-a)**2*Ip; xo = X*Ip+s/2*q
    H = np.einsum('ab,cd,ef->acebdf', I4, P, I4)+u/2*(np.einsum('ab,cd,ef->acebdf', DD, Ip, I4)+np.einsum('ab,cd,ef->acebdf', I4, Ip, DD))
    H -= np.einsum('aebf,cd->acebdf', C4.reshape(4, 4, 4, 4), xo)
    n = 16*npn; w, U = np.linalg.eigh(H.reshape(n, n)); return ((U*np.exp(-tau*(w-w[0])))@U.T).reshape(4, npn, 4, 4, npn, 4)

def split(M, D):
    U, S, V = np.linalg.svd(M, full_matrices=False); k = min(D, int((S > S[0]*1e-9).sum())); S = S[:k]/np.linalg.norm(S[:k]); return U[:, :k], S, V[:k]

def evolve(a, u, nu, X, Y, D, npn, sched, st=None, seed=1):
    if st is None:
        rng = np.random.default_rng(seed); G = [np.zeros((1, 4, 1)), np.zeros((1, npn, 1)), np.zeros((1, 4, 1)), np.zeros((1, npn, 1))]
        G[0][0, 1, 0] = G[2][0, 2, 0] = 1; G[1][0, 0, 0] = G[3][0, 0, 0] = 1; lam = [np.ones(1)]*4
        G = [g+1e-2*rng.standard_normal(g.shape) for g in G]
    else: G, lam = list(st[0]), list(st[1])
    for tau, ns in sched:
        U = [gate(X, a, u, nu, npn, tau), gate(Y, a, u, nu, npn, tau)]; Uh = gate(X, a, u, nu, npn, tau/2)
        for h, Ug in [(0, Uh)]+[(1, U[1]), (0, U[0])]*(ns-1)+[(1, U[1]), (0, Uh)]:
            i, j, k = 2*h, 2*h+1, (2*h+2) % 4; l0, l1, l2, l3 = lam[i], lam[j], lam[k], lam[(k+1) % 4]
            th = np.einsum('a,apb,b,bqc->apqc', l0, G[i], l1, G[j], optimize=True); th = np.einsum('apqc,c,crd,d->apqrd', th, l2, G[k], l3, optimize=True)
            th = np.einsum('xyzpqr,apqrd->axyzd', Ug, th, optimize=True); Da, Dd = th.shape[0], th.shape[4]
            A, S1, R = split(th.reshape(Da*4, -1), D); R = S1[:, None]*R; B, S2, CC = split(R.reshape(len(S1)*npn, -1), D)
            G[i] = A.reshape(Da, 4, -1)/np.maximum(l0, 1e-9)[:, None, None]; lam[j] = S1; G[j] = B.reshape(len(S1), npn, -1)/S1[:, None, None]
            lam[k] = S2; G[k] = CC.reshape(len(S2), 4, Dd)/np.maximum(l3, 1e-9)[None, None, :]
    return G, lam

def isometric(G, lam, cut=1e-10):
    """four tensors (phys, D, D') with sum_s A_s^T A_s = 1 up to rounding, same state in the bulk"""
    T = [(lam[i][:, None, None]*G[i]).transpose(1, 0, 2) for i in range(4)]
    for _ in range(3):
        L = np.eye(T[0].shape[1])
        for _ in range(400):
            Lo = L; Ls = [L]
            for A in T: L = (A.transpose(0, 2, 1)@(L@A)).sum(0); L = (L+L.T)/2; Ls.append(L)
            L = L/np.trace(L)
            if np.abs(L-Lo/np.trace(Lo)).max() < 1e-15: break
        sq = []
        for k in range(4):
            w, U = np.linalg.eigh(Ls[k]/np.trace(Ls[k])); keep = w > cut; sq.append((np.sqrt(w[keep])[:, None]*U[:, keep].T, U[:, keep]/np.sqrt(w[keep])))
        T = [sq[k][0]@T[k]@sq[(k+1) % 4][1] for k in range(4)]
        for k in range(4): T[k] = T[k]/np.sqrt(np.trace((T[k].transpose(0, 2, 1)@T[k]).sum(0))/T[k].shape[2])
    return T

def averages(T, M=3000):
    """nine averages per site for an open block of M cells: identity on the left index (a mixture of block states), unit vector v on the right.
    Contraction from the right, R -> sum_s A_s R A_s^T, does not increase the trace norm (up to the isometry defect delta), so rounding errors only add up.
    Returns (averages, bound for the error of every average).  Rounding: conventional matrix products, |fl(AB)-AB| <= n 2^-53 |A||B|."""
    npn = T[1].shape[0]; U = 1.2e-16; b = np.diag(np.sqrt(np.arange(1, npn)), 1); q = b+b.T; nb = b.T@b; Dm = max(max(A.shape[1:]) for A in T)
    delta = max(np.linalg.norm((A.transpose(0, 2, 1)@A).sum(0)-np.eye(A.shape[2])) for A in T)*1.01+4*Dm**2*U
    fa = [float(sum(np.linalg.norm(x)**2 for x in A)) for A in T]
    def mp(R, k, O=None):
        A = T[k]; K = A if O is None else np.tensordot(O, A, (1, 0)); return (K@(R@A.transpose(0, 2, 1))).sum(0)
    R = np.eye(T[0].shape[1])/T[0].shape[1]                       # heuristic choice of v
    for _ in range(300):
        for k in (3, 2, 1, 0): R = mp(R, k)
        R = (R+R.T)/2; R /= np.trace(R)
    v = np.linalg.eigh(R)[1][:, -1]; v = v/np.linalg.norm(v); R = np.outer(v, v)
    nq = 2*np.sqrt(npn); a = np.zeros(9); er = np.zeros(9); eR = 4e-15; P = None; eP = 0.
    rnd = lambda k, x, o=1.: (2*Dm+T[k].shape[0]+8)*U*fa[k]*o*x*np.sqrt(Dm)*1.1; tr = lambda Z: float(np.trace(Z)); up = 1+4*M*4*delta
    for _ in range(M):
        for ph, el, ix in ((3, 2, (4, 5, 6, 7)), (1, 0, (0, 1, 2, 3))):   # oscillator ph between electron el and the electron to its right (operators in P)
            x = 1.0+eR
            a[ix[0]] += tr(mp(R, ph, nb)); a[ix[1]] += tr(mp(R, ph, q)); er[ix[0]] += npn*eR+rnd(ph, x, npn); er[ix[1]] += nq*eR+rnd(ph, x, nq)
            if P is not None:
                for k in range(4):
                    a[ix[2]] += tr(mp(mp(P[k], ph), el, OPS[DAG[k]])); a[ix[3]] += tr(mp(mp(P[k], ph, q), el, OPS[DAG[k]]))
                er[ix[2]] += 4*(eP+rnd(ph, 1+eP)+rnd(el, 1+eP)); er[ix[3]] += 4*nq*(eP+rnd(ph, 1+eP)+rnd(el, 1+eP))
            R = mp(R, ph); eR += rnd(ph, x); a[8] += tr(mp(R, el, DD)); er[8] += eR+rnd(el, x)
            P = [mp(R, el, OPS[k]) for k in range(4)]; eP = eR+rnd(el, x); R = mp(R, el); eR += rnd(el, x)
    n = 2*M; a /= n; er = er/n; nrm = eR+up-1
    e = float((er.max()*up+(np.abs(a).max()+1)*nrm)*1.2+1e-13); return a, e

def coefficients(av, err, X, Y, a1, a2, u1, u2, reserve=1e-6):
    """E(nu) <= c1 + c2 nu + c3 sqrt(nu) at the four corners (a1,u1), (a1,u2), (a2,u1), (a2,u2)"""
    n1, q1, c1, qc1, n2, q2, c2, qc2, d = av; out = []; e0 = (abs(X)+abs(Y)+2*abs(X-a1)+2*abs(Y-a1)+u2+4)*err+1e-10+reserve
    for a in (a1, a2):
        for u in (u1, u2): out += [((X-a)**2+(Y-a)**2)/2-X*c1-Y*c2+u*d+e0, n1+n2, (X-a)*q1+(Y-a)*q2-(qc1+qc2)/2]
    return [float(z) for z in out]

def make(a, u, nu, X, Y, D, npn):
    """three rounds of evolution, displacements corrected by the balance of forces; returns tensors and displacements"""
    st = None
    for sched, M in ((((.2, 40), (.08, 60)), 100), (((.03, 150),), 100), (((.01, 200),), 0)):
        st = evolve(a, u, nu, X, Y, D, npn, sched, st)
        if M: av, _ = averages(isometric(*st), M); X, Y = a+av[2], a+av[6]
    return isometric(*st), float(X), float(Y)

if __name__ == '__main__':
    guard(100); start = {t[0]: t[1:] for t in map(str.split, open(sys.argv[1]))}; ids = sys.argv[3:]; bad = n = 0; worst = -1e9
    for l in open(sys.argv[2]):
        t = l.split()
        if len(t) < 8 or t[0] not in ('RUN', 'SMALL') or t[6] == 'XY' or (ids and t[1] not in ids): continue
        a1, a2, u1, u2 = map(float, t[2:6]); given = list(map(float, t[6:18])); top = float(t[18]); a, u, nu, X, Y = map(float, start[t[1]][:5]); D, npn = map(int, start[t[1]][5:])
        T, X, Y = make(a, u, nu, X, Y, D, npn); av, err = averages(T); new = coefficients(av, err, X, Y, a1, a2, u1, u2, 0.)
        d = max(new[3*k]+new[3*k+1]*z+new[3*k+2]*z**.5-given[3*k]-given[3*k+1]*z-given[3*k+2]*z**.5 for k in range(4) for z in np.linspace(top/3 if t[0] == 'RUN' else 0, top, 9)); n += 1; bad += d > 0; worst = max(worst, d)
        if d > 0: print(t[1], 'coefficients too small by %.1e' % d, flush=True)
    print('trial energies: %d input lines, stored bound too small in %d ; largest (new bound - stored bound) %.1e ; %.0f MB' % (n, bad, worst, rss())); print('RESULT', 'PASS' if n and not bad else 'FAIL'); sys.exit(0 if n and not bad else 1)

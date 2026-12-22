# Exact diagonalisation of small arrays H_q = sum C_x (n_x-q_x)^2 - sum J_b cos(theta_x-theta_y).  Only the charge states with sum n_x^2 <= K are kept.
# Floating point, numpy only.  The total charge N is conserved: every matrix is built in one sector N, large ones are only applied to vectors.
import numpy as np
def ring(n): return [(i, (i+1) % n) for i in range(n)]
def torus(a, b): return [e for i in range(a) for j in range(b) for e in ((i*b+j, ((i+1) % a)*b+j), (i*b+j, i*b+(j+1) % b))]
def cube(): return [(i, i ^ (1 << k)) for i in range(8) for k in range(3) if not i >> k & 1]
def lines(kind, a, b): return [list(range(a))] if kind == 'ring' else [[2*(i*b+j) for i in range(a)] for j in range(b)]   # bonds of direction 1, line by line
def lowest(mul, D, x, tol=1e-9, steps=2000):    # lowest eigenvalue and eigenvector of an operator with diagonal D: preconditioned conjugate gradients
    x = x/np.linalg.norm(x); Hx = mul(x); p = Hp = None
    for k in range(steps):
        e = np.vdot(x, Hx).real; r = Hx-e*x
        if np.linalg.norm(r) < tol:
            Hx = mul(x); e = np.vdot(x, Hx).real; r = Hx-e*x
            if np.linalg.norm(r) < tol: return e, x
        r /= np.maximum(D-e, .1); B = [x, r] if p is None else [x, r, p]
        r -= np.vdot(x, r)*x; r /= np.linalg.norm(r); Hr = mul(r); HB = [Hx, Hr] if p is None else [Hx, Hr, Hp]
        S = np.array([[np.vdot(a, b) for b in B] for a in B]); M = np.array([[np.vdot(a, b) for b in HB] for a in B]); d = np.diag(S).real**-.5
        L = np.linalg.inv(np.linalg.cholesky(S*np.outer(d, d))); c = np.linalg.eigh(L@(M*np.outer(d, d))@L.conj().T)[1][:, 0]; c = d*(L.conj().T@c)
        r *= c[1]; Hr *= c[1]
        if p is not None: r += c[2]*p; Hr += c[2]*Hp
        p, Hp = r, Hr; x = c[0]*x+p; Hx = c[0]*Hx+Hp; n = np.linalg.norm(x); x /= n; Hx /= n
    raise SystemExit('FAILED no convergence')
class Sector:                                   # fixed total charge N
    def __init__(s, nv, bonds, J, C, q, N, K):
        s.nv, s.b, s.J, s.C, s.q, s.K = nv, bonds, np.array(J, float), np.array(C, float), np.array(q, float), K; c = int(K**.5); m = 2*c+1; st = np.zeros((1, 0), np.int8)
        for k in range(nv):                     # the remaining islands need at least R^2/rest
            st = np.concatenate([np.hstack([st, np.full((len(st), 1), v, np.int8)]) for v in range(-c, c+1)]); R, rest = N-st.sum(1, dtype=int), nv-k-1; sq = s.square(st)
            st = st[sq*rest+R*R <= K*rest] if rest else st[(R == 0) & (sq <= K)]
        key = sum((st[:, k].astype(np.int64)+c)*m**k for k in range(nv)); o = np.argsort(key); s.pw = m**np.arange(nv); s.st, s.key, s.dim = st[o], key[o], len(o); s.sq = s.square(s.st)
        s.D = sum(s.C[x]*(s.st[:, x]-s.q[x])**2 for x in range(nv)); s.idx = [s.pair(x, y) for x, y in bonds]
    def square(s, st): return sum(st[:, k].astype(np.int32)**2 for k in range(st.shape[1]))
    def pair(s, x, y):                          # exp(i(theta_x-theta_y)) maps the state i[k] to the state j[k]: n_x+1, n_y-1
        i = np.nonzero(s.sq+2*(s.st[:, x].astype(np.int32)-s.st[:, y]+1) <= s.K)[0]; return i.astype(np.int32), np.searchsorted(s.key, s.key[i]+s.pw[x]-s.pw[y]).astype(np.int32)
    def mul(s, v, A=None):                      # H v, with phases A on the bonds
        out = s.D*v
        for k, (i, j) in enumerate(s.idx):
            c = s.J[k]/2*(1. if A is None else np.exp(1j*A[k])); out[j] -= c*v[i]; out[i] -= np.conj(c)*v[j]
        return out
    def dense(s, A=None):
        H = np.diag(s.D).astype(float if A is None else complex)
        for k, (i, j) in enumerate(s.idx): c = s.J[k]/2*(1. if A is None else np.exp(1j*A[k])); H[j, i] -= c; H[i, j] -= np.conj(c)
        return H
    def ground(s, A=None, start=None):
        if s.dim < 300: w, v = np.linalg.eigh(s.dense(A)); return w[0], v[:, 0]
        x = np.exp(-s.sq.astype(float)) if start is None else start
        return lowest(lambda v: s.mul(v, A), s.D, x if A is None else x.astype(complex))
    def G(s, v):
        g = np.eye(s.nv)
        for x in range(s.nv):
            for y in range(x): i, j = s.pair(x, y); g[x, y] = g[y, x] = np.vdot(v[j], v[i]).real
        return g
    def rim(s):                                 # states from which some hop leads out of the space
        return np.any([s.sq+2*(e*(s.st[:, x].astype(np.int32)-s.st[:, y])+1) > s.K for x, y in s.b for e in (1, -1)], 0)
    def edge(s, v): return np.sum(v[s.rim()]**2)
class Thermal:                                  # all sectors N, temperature T
    def __init__(s, nv, bonds, K): M = int((nv*K)**.5); s.nv, s.b = nv, bonds; s.sec = [Sector(nv, bonds, np.ones(len(bonds)), np.ones(nv), np.zeros(nv), N, K) for N in range(-M, M+1)]; s.r = [x.rim() for x in s.sec]
    def solve(s, J, C, q, T, A=None):           # returns the free energy; keeps the density matrices
        w, v = [], []
        for x in s.sec:
            x.J = np.array(J, float); x.D = sum(C[k]*(x.st[:, k]-q[k])**2 for k in range(s.nv)); a, u = np.linalg.eigh(x.dense(A)); w.append(a); v.append(u)
        e0 = min(a[0] for a in w); p = [np.exp(-(a-e0)/T) for a in w]; Z = sum(a.sum() for a in p); s.rho = [(u*(a/Z))@u.conj().T for u, a in zip(v, p)]; return e0-T*np.log(Z)
    def tail(s): return sum(np.diag(a).real[r].sum() for a, r in zip(s.rho, s.r))
    def G(s):
        g = np.eye(s.nv)
        for a in range(s.nv):
            for b in range(a): g[a, b] = g[b, a] = sum(r[i, j].sum().real for r, (i, j) in ((r, x.pair(a, b)) for x, r in zip(s.sec, s.rho)))
        return g
class Full:                                     # all charges in one dense matrix, temperature T, |n_x| <= cut; also gives exp(i theta_x) for one island
    def __init__(s, nv, bonds, cut):
        m = 2*cut+1; n = np.arange(m)-cut; e = lambda A, x: np.kron(np.kron(np.eye(m**x), A), np.eye(m**(nv-x-1)))
        s.nv, s.b = nv, bonds; s.N = np.array([np.diag(e(np.diag(n.astype(float)), x)) for x in range(nv)]); s.S = [e(np.eye(m, k=-1), x) for x in range(nv)]
        s.edge = (np.abs(s.N) == cut).any(0)
    def solve(s, J, C, q, T):
        H = np.diag(((s.N-np.array(q)[:, None])**2*np.array(C)[:, None]).sum(0))
        for k, (x, y) in enumerate(s.b): t = s.S[x]@s.S[y].T; H = H-J[k]/2*(t+t.T)
        w, v = np.linalg.eigh(H); p = np.exp(-(w-w[0])/T); return w, v, p/p.sum()
    def tail(s, v, p): return ((v**2*p).sum(1)[s.edge]).sum()
def stiffness_bound(b, J, g, A, ln):            # lower bound for F''(0) from (5.2) with c = a, the weights (5.1) and gamma_u proportional to sigma^2, for a correlation matrix g
    num = den = 0
    for L in ln:
        a = A[L[0]]
        if a == 0: continue
        sig = g[[b[k][0] for k in L], :].min(0); gam = sig**2/np.sum(sig**2)
        for k in L: x, y = b[k]; w = gam/(g[x]*g[y]); num += a*a; den += a*a/(J[k]/2)*2*w@(g*g)@w
    return 2*num**2/den
def rowmax(b, J, nv): return max(sum(J[k] for k, e in enumerate(b) if u in e) for u in range(nv))
def walk(b, J, C, q, nv):                       # the matrix K in (1.9)
    K = np.zeros((nv, nv))
    for k, (x, y) in enumerate(b): K[x, y] += J[k]/(C[x]*(1-4*q[x]**2)); K[y, x] += J[k]/(C[y]*(1-4*q[y]**2))
    return K
class Tally:
    def __init__(s): s.n, s.v, s.r, s.skipped = {}, {}, {}, 0
    def add(s, k, lhs, rhs, tol=1e-7):          # claim lhs <= rhs
        s.n[k] = s.n.get(k, 0)+1; s.v[k] = s.v.get(k, 0)+int(lhs > rhs*(1+tol)+1e-9); s.r[k] = max(s.r.get(k, 0.), lhs/rhs if rhs > 0 else 0.)
    def show(s, word, ratio=True):
        if s.skipped: print('skipped because the rim of the charge space has too much weight: %d' % s.skipped)
        for k in s.n: print('%-5s %-42s cases %3d  violated %3d%s' % (word, k, s.n[k], s.v[k], '  largest ratio of the two sides %.3f' % s.r[k] if ratio else ''))

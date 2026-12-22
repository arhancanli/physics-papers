# Test (not part of the proof): exact diagonalisation on small tori.  Checks convexity of E_N, the inequality before anything is
# dropped (all momenta), the infrared bound of the paper, the formula for M_q and the lower bound of mu.
# usage: small_tori.py [control]        (control: attractive interaction; convexity must fail)
import itertools, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
class Box:
    def __init__(s, dims):
        s.dims = dims; s.sites = list(itertools.product(*map(range, dims))); s.V = len(s.sites); ix = {x: i for i, x in enumerate(s.sites)}
        s.bonds = [(ix[x], ix[tuple((x[j]+(j == a)) % L for j, L in enumerate(dims))]) for x in s.sites for a in range(len(dims))]; s.cache = {}
    def basis(s, N):
        out = []
        def rec(p, left):
            if len(p) == s.V-1: out.append(tuple(p+[left])); return
            for a in range(left+1): rec(p+[a], left-a)
        rec([], N); return out, {t: i for i, t in enumerate(out)}
    def ham(s, N, U):
        if N not in s.cache:
            st, ix = s.basis(N); r, c, v = [], [], []
            for i, t in enumerate(st):
                for x, y in s.bonds:
                    for p, q in ((x, y), (y, x)):
                        if t[q]: w = list(t); w[q] -= 1; w[p] += 1; r.append(ix[tuple(w)]); c.append(i); v.append(-np.sqrt(t[q]*w[p]))
            A = np.array(st, float).reshape(len(st), s.V); s.cache[N] = st, ix, sp.csr_matrix((v, (r, c)), shape=(len(st),)*2), (A*(A-1)).sum(1)/2
        st, ix, K, W = s.cache[N]; return st, ix, (K+U*sp.diags(W)).tocsr(), W
def ground(H):
    if H.shape[0] < 400: w, v = np.linalg.eigh(H.toarray())
    else: w, v = sl.eigsh(H, k=1, which='SA', tol=1e-11, v0=np.ones(H.shape[0]))
    return w[0], np.abs(v[:, 0])
def run(box, N, U):
    dims = box.dims; V = box.V; H = {n: box.ham(n, U) for n in (N-1, N, N+1)}; E = {n: ground(H[n][2])[0] for n in H}; psi = ground(H[N][2])[1]; gap = E[N+1]+E[N-1]-2*E[N]
    if U < 0: return gap, None
    st = H[N][0]
    def act(x, up):
        n = N+1 if up else N-1; out = np.zeros(len(H[n][0]))
        for i, t in enumerate(st):
            if up or t[x]: w = list(t); w[x] += 1 if up else -1; out[H[n][1][tuple(w)]] += np.sqrt(t[x]+1 if up else t[x])*psi[i]
        return out
    A = np.array([act(x, 0) for x in range(V)]); C = np.array([act(x, 1) for x in range(V)]); qs = list(itertools.product(*map(range, dims))); o = qs[0]
    wave = lambda q: np.exp(2j*np.pi*np.array([sum(a*b/L for a, b, L in zip(q, x, dims)) for x in box.sites]))/np.sqrt(V)
    c, yp, ym = {}, {}, {}
    for q in qs:
        u = wave(q).conj()@A; w = wave(q)@C; c[q] = np.vdot(u, u).real
        ym[q] = np.vdot(u, H[N-1][2]@u).real-E[N]*c[q]; yp[q] = np.vdot(w, H[N+1][2]@w).real-E[N]*(c[q]+1)
    eps = lambda q: sum(2-2*np.cos(2*np.pi*k/L) for k, L in zip(q, dims)); G = sum(np.cos(2*np.pi*q[0]/dims[0])*c[q] for q in qs)/V; mu = E[N]-E[N-1]; M0 = yp[o]+ym[o]-mu; r1 = r2 = 0
    for q in qs:
        for j, L in enumerate(dims):
            s = 0
            for p in qs:
                k = tuple((x+y) % M for x, y, M in zip(p, q, dims)); Y = yp[k]*c[p]+(c[k]+1)*ym[p]
                if Y > 1e-12: s += np.sin(2*np.pi*p[j]/L+np.pi*q[j]/L)**2*((c[k]+1)*c[p])**2/Y
            r1 = max(r1, s/(G*V/4))
        if q != o:
            M = yp[q]+ym[q]-mu; assert abs(yp[q]+ym[q]-(eps(q)-2*len(dims)+2*U*N/V)) < 1e-7
            r2 = max(r2, eps(q)*c[o]*(2*c[q]+1)**2/(G*V*(M+(c[q]+1)*M0/c[o])))
    I = U*(psi**2@H[N][3]); assert mu >= (E[N]+I)/N-1e-9 and gap > 0 and r1 <= 1 and r2 <= 1
    print('box', dims, ' N', N, ' U', U, ' convexity gap %.3f' % gap, ' first inequality %.3f' % r1, ' infrared bound %.3f' % r2, ' condensate fraction %.3f' % (c[o]/N), flush=True)
    return gap, r2
if __name__ == '__main__':
    if 'control' in sys.argv[1:]:
        v = [run(Box((3, 3)), N, -2.0)[0] for N in (2, 3, 4)]; print('attractive interaction: E_{N+1}+E_{N-1}-2E_N =', ' '.join('%.3f' % x for x in v))
        print('REFUSED' if max(v) < 0 else 'CONTROL ACCEPTED'); sys.exit(1 if max(v) < 0 else 0)
    for dims, N, Us in (((6,), 6, (1, 9, 40)), ((3, 3), 5, (2, 9)), ((3, 3), 7, (9,)), ((3, 3, 3), 2, (2, 9)), ((3, 3, 3), 3, (9,))):
        b = Box(dims)
        for U in Us: run(b, N, U)
    print('RESULT small_tori no inequality violated (columns: left side divided by right side)')

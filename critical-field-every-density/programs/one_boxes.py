"""Set one, program 3. Constants on boxes (Lemma 6.1), gauge fields on boxes (Lemma 6.2) and the covering (9.1). Floating point.
Control, a fixed weight: for W = 0.9 K/64^2 at every site and a threshold that grows with the scale (K r^3/64^2 in the place of K/r^3) the
covering must fail."""
import resource, sys, time
import numpy as np, scipy.sparse as sp
rng = np.random.default_rng(3); t0 = time.time()
def path(n): return sp.diags([-np.ones(n-1), np.ones(n-1)], [0, 1], shape=(n-1, n)).tocsr()
def box(n):
    a, b, c = n; I = sp.identity; k = sp.kron; d = [path(a), path(b), path(c)]
    G = sp.vstack([k(k(d[0], I(b)), I(c)), k(k(I(a), d[1]), I(c)), k(k(I(a), I(b)), d[2])]).tocsr()
    e = ((a-1)*b*c, a*(b-1)*c, a*b*(c-1)); Z = lambda r, s: sp.csr_matrix((r, s))
    rows = ([-k(k(I(a-1), d[1]), I(c)), k(k(d[0], I(b-1)), I(c)), None], [-k(k(I(a-1), I(b)), d[2]), None, k(k(d[0], I(b)), I(c-1))], [None, -k(k(I(a), I(b-1)), d[2]), k(k(I(a), d[1]), I(c-1))])
    return G, sp.bmat([[m if m is not None else Z(next(x.shape[0] for x in r if x is not None), s) for m, s in zip(r, e)] for r in rows]).tocsr()
cgmax = 0; chmax = 0; hodge = 9; poin = 9
for n in [(4, 4, 4), (5, 6, 5), (7, 6, 7), (8, 8, 8), (10, 10, 10)]:
    G, C = box(n); assert abs(C@G).max() == 0
    w, V = np.linalg.eigh((G.T@G).toarray()); P = (V[:, 1:]/w[1:])@V[:, 1:].T; cg = P.diagonal().max(); r = min(n)
    def child(t):
        m = np.zeros(n); m[tuple(slice(0, x//2) if q == 0 else slice(x//2, x) for q, x in zip(t, n))] = 1; return (m/m.sum()).ravel()
    q = max((child((0, 0, 0))-child(t))@P@(child((0, 0, 0))-child(t)) for t in [(1, 0, 0), (1, 1, 0), (1, 1, 1)])
    cgmax = max(cgmax, cg); chmax = max(chmax, r*q); poin = min(poin, w[1]*max(n)**2/4); s = ''
    if C.shape[1] < 700:
        ww = np.linalg.eigvalsh((C.T@C).toarray()); h = ww[ww > 1e-9].min()*max(n)**2/4; hodge = min(hodge, h); s = f'; least non-zero eigenvalue of curl* curl times n^2/4: {h:.3f}'
    print(n, f'(c): C_G >= {cg:.4f}; (b): r * |difference of the means of two children|^2 <= {r*q:.4f} sum |grad|^2; (a): eigenvalue times n^2/4 {w[1]*max(n)**2/4:.3f}', s, flush=True)
def cover(W, K, J, turned=False):
    L = W.shape[0]; tot = 0.; prev = None
    for j in range(J, 0, -1):
        r = L >> j; S = W.reshape(2**j, r, 2**j, r, 2**j, r).sum((1, 3, 5)); inF = S >= (K*r**3/64**2 if turned else K/r**3)
        sub = np.zeros_like(inF) if prev is None else prev.reshape(2**j, 2, 2**j, 2, 2**j, 2).any((1, 3, 5))
        tot += S[inF & ~sub].sum(); prev = inF | sub
    return tot
worst = 0; W = np.full((64,)*3, .9/64**2); ctrl = W.sum()/(9*cover(W, 1., 4, True)+64/64**3); assert W.sum() <= 9*cover(W, 1., 4)+64/64**3
for t in range(60):
    L = 64; J = 4; K = 10**rng.uniform(-2, 3); W = 6*rng.uniform(size=(L,)*3)**rng.uniform(1, 60)*10**rng.uniform(-6, 0)
    if t % 3 == 0: x = np.indices((L,)*3)-L//2; W = 6/(1+x[0]**2+x[1]**2)**rng.uniform(.5, 3)
    if t % 3 == 1: W = W*(rng.uniform(size=W.shape) < 10**rng.uniform(-4, 0))
    worst = max(worst, W.sum()/(9*cover(W, K, J)+64*K/L**3))
print(f'covering (9.1), 60 weights: largest left side / right side {worst:.3f}; control {ctrl:.1f} (must be above 1)')
print(f'VALUE covering {worst:.4f}\nVALUE control {ctrl:.3f}\nVALUE C_G {cgmax:.4f}\nVALUE children {chmax:.4f}\nVALUE hodge {hodge:.4f}\nVALUE poincare {poin:.4f}')
ok = worst <= 1 and ctrl > 1 and hodge >= 1 and poin >= 1
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)

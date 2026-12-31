# Lemma 5.3 and each single reflection in its proof, on two-dimensional boxes with free or periodic boundary, planes through sites or through bonds (floating point);
# Lemma 3.9 (moving a leg), V <= G G and the Gaussian bound of Lemma 3.5 on random graphs with 5 vertices.
# Angles on Q equidistant values, transfer matrix along the second coordinate: exact for the model with Q angles; for the rotator the error is of the size of the
# Q-th Bessel coefficient I_Q(b)/I_0(b) (aliasing).
# Lines with CONTROL are false statements and must fail.   usage: reflection.py
import sys, numpy as np, itertools, time, resource
t0 = time.time(); peak = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def box(W, H, Q, b, per):
    """returns corr(charges) with charges dict (col,row)->int : <exp(i sum c t)>; per = (periodic in direction 1, periodic in direction 2 handled by trace)"""
    th = 2*np.pi*np.arange(Q)/Q; st = np.array(list(itertools.product(range(Q), repeat=W)))
    n = len(st); e = np.zeros(n)
    for i in range(W-1): e += np.cos(th[st[:, i]]-th[st[:, i+1]])
    if per[0]: e += np.cos(th[st[:, 0]]-th[st[:, W-1]])
    k = np.exp(b*np.cos(th[:, None]-th[None, :]))
    def T(A):                       # apply bonds between rows to the last axes, A shape (..., n)
        sh = A.shape; B = A.reshape((-1,)+(Q,)*W)
        for i in range(W): B = np.moveaxis(np.tensordot(B, k, axes=([1+i], [0])), -1, 1+i)
        return B.reshape(sh)
    w = np.exp(b*e-b*W); k *= np.exp(-b)
    def corr(ch):
        ph = [w*np.exp(1j*sum(ch.get((i, r), 0)*th[st[:, i]] for i in range(W))) if any((i, r) in ch for i in range(W)) else w for r in range(H)]
        if not per[1]:
            A = ph[0].astype(complex)
            for r in range(1, H): A = T(A)*ph[r]
            return A.sum()
        s = 0
        A = np.diag(ph[0]).astype(complex)          # start row fixed, trace at the end (small n only)
        for r in range(1, H): A = T(A)*ph[r]
        return np.trace(T(A))
    Z = corr({}).real
    return lambda ch: (corr({p: c for p, c in ch.items() if c}).real)/Z
def chg(*pr):
    d = {}
    for p, c in pr: d[p] = d.get(p, 0)+c
    return d
res = {}
def rec(n, slack, tol=1e-9):
    r = res.setdefault(n, [0, 1e9, 0]); r[0] += 1; r[1] = min(r[1], slack); r[2] += slack < -tol
CASES = [(3, 3, 14, (0, 0)), (3, 5, 12, (0, 0)), (2, 5, 20, (0, 0)), (2, 4, 20, (0, 0)), (3, 4, 12, (0, 0)), (4, 3, 7, (0, 0)), (3, 5, 12, (1, 0)), (4, 3, 7, (1, 0)), (2, 6, 14, (0, 1)), (2, 4, 14, (0, 1))]
for W, H, Q, per in CASES:
    for b in (.2, .7, 1.2, 2.5) if Q >= 12 else (.2, .5):
        c = box(W, H, Q, b, per); R = lambda p, i: (W-1-p[0], p[1]) if i == 0 else (p[0], H-1-p[1])
        S = lambda A, B: c(chg(*[(p, 1) for p in A], *[(p, -1) for p in B])); pts = list(itertools.product(range(W), range(H))); tag = 'W%d H%d per%d%d' % (W, H, *per)
        # pairs X,O mirror images in one direction and on the plane (or for bond planes: Lemma needs X,O on the axis, only possible for odd width in the other direction)
        pairs = [((i, r), (i, H-1-r)) for i in range(W) if 2*i == W-1 for r in range(H//2)] + [((i, r), (W-1-i, r)) for r in range(H) if 2*r == H-1 for i in range(W//2)]
        gen = [((i, r), (i, H-1-r)) for i in range(W) for r in range(H//2)]        # mirror pairs only (single reflection in direction 2)
        for X, O in pairs:
            for v in pts:
                mv = R(R(v, 0), 1); rec('Lemma 5.3 '+tag, S([X, O], [v, mv])-S([X, O], [v, v]))
                rec('CONTROL Lemma 5.3 reversed', S([X, O], [v, v])-S([X, O], [v, mv]))
        for X, O in gen:
            for v in pts:
                for y in pts:
                    if (2*v[1]-H+1)*(2*y[1]-H+1) > 0: rec('single reflection, X,O mirror images '+tag, S([X, O], [v, R(y, 1)])-S([X, O], [v, y]))
        if W == 3:
            for X in [(1, r) for r in range(H)]:
                for O in [(1, r) for r in range(H)]:
                    for v in pts:
                        for y in pts:
                            if (2*v[0]-W+1)*(2*y[0]-W+1) > 0: rec('single reflection, X,O on the plane '+tag, S([X, O], [v, R(y, 0)])-S([X, O], [v, y]))
        if W == 2 and not per[1]:
            for X in [(0, r) for r in range(H)]:                       # X,O NOT symmetric: must fail somewhere
                for O in [(0, r) for r in range(H)]:
                    for v in [(0, r) for r in range(H)]: rec('CONTROL X,O on one side of the plane', S([X, O], [v, R(v, 0)])-S([X, O], [v, v]))
        if peak() > 280: print('memory'); sys.exit(1)
    print('done', W, H, Q, per, round(time.time()-t0), flush=True)
# Lemma 3.9 and simple bounds on complete graphs with 5 vertices, random couplings, 16 angles, vertex 4 fixed at angle 0
rng = np.random.default_rng(5); Q = 16; th = 2*np.pi*np.arange(Q)/Q; g = np.meshgrid(*[th]*4, indexing='ij'); t = [a.ravel() for a in g]+[np.zeros(Q**4)]
def slack7(J):
    E = sum(J[i][j]*np.cos(t[i]-t[j]) for i in range(5) for j in range(i)); wgt = np.exp(E-E.max()); wgt /= wgt.sum()
    f = lambda A, B: float(np.dot(wgt, np.cos(sum(t[i] for i in A)-sum(t[j] for j in B)))); G = lambda i, j: f([i], [j]); V = lambda i, j, w: f([i, j], [w, w])
    out = []
    X, y, w = 2, 3, 4
    for A in ([0, 1], [0]):
        if min(G(p, X) for p in A) < 1e-6 or V(X, y, w) < 1e-9: return [1e300, 1e300], 0, 0
        br = sum(G(p, q)*(G(p, X)*V(q, y, w)+G(q, X)*V(p, y, w)+G(y, X)*V(p, q, w)) for p in A for q in A); out.append(V(X, y, w)*br/max(sum(V(p, y, w)*G(p, X) for p in A)**2, 1e-300))
    vgg = min(G(i, k)*G(j, k)-V(i, j, k) for i in range(5) for j in range(5) for k in range(5) if k not in (i, j)); s6 = sum(G(0, i)*G(1, j)*G(2, k) for i, j, k in itertools.permutations([3, 4, 4]))-f([0, 1, 2], [3, 4, 4])
    return out, vgg, s6
for it in range(500):
    J = np.zeros((5, 5)); 
    for i in range(5):
        for j in range(i): J[i][j] = rng.choice([0, rng.exponential(.5), rng.exponential(1.)])
    o, vg, s6 = slack7(J)
    if o[0] > 1e200 or o[1] > 1e200: continue
    rec('Lemma 3.9: right/left - 1', min(o)-1); rec('V <= GG', vg); rec('Lemma 3.5, three pairs, one double point', s6); rec('CONTROL Lemma 3.9 with 0.3 V', .3*min(o)-1)
print('seconds', round(time.time()-t0), 'peak MB', round(peak()))
for n, r in res.items(): print('%-55s cases %6d smallest slack %.3e violations %d' % (n, *r))
print('RESULT ok: no violation, and all controls fail' if all((r[2] > 0) == n.startswith('CONTROL') for n, r in res.items()) else 'RESULT BAD')

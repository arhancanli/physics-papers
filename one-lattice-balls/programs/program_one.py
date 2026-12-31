# Tests for the paper (numpy, floating point, no proof). usage: python -I -B program_one.py
import itertools, resource
import numpy as np
rng = np.random.default_rng(7)
S = [b for b in itertools.product((-1, 0, 1), repeat=3) if sum(x*x for x in b) == 2]
HALF = [b for b in S if b > tuple(-x for x in b)]
EPS = 0.05
def stiff(b):
    n = np.array(b)/2**.5
    return (1-EPS)*np.outer(n, n)+EPS*np.eye(3)
KB = {b: stiff(b) for b in S}

# A. perfect harmonic crystal: free energy per site f, and the kernel of the averages K_r
def dyn(q):
    M = np.zeros(q.shape[:-1]+(3, 3))
    for b in HALF: M += 2*(1-np.cos(q@np.array(b, float)))[..., None, None]*KB[b]
    return M
def f_grid(n):
    g = (np.arange(n)+.5)/n*2*np.pi; s = 0.; c = 0
    for x in g:
        q = np.stack(np.meshgrid([x], g, g, indexing='ij'), -1).reshape(-1, 3)
        s += np.linalg.slogdet(dyn(q))[1].sum(); c += len(q)
    return 1.5*np.log(2*np.pi)-s/c/2
f1, f2 = f_grid(40), f_grid(80); f = f2+(f2-f1)/7
print('A free energy per site f = %.5f' % f)
g = (np.arange(96)+.5)/96*2*np.pi
sym = np.zeros((96,)*3)
for b in HALF: sym += 2*(1-np.cos(g[:, None, None]*b[0]+g[None, :, None]*b[1]+g[None, None, :]*b[2]))
t = np.arccos(np.clip(1-sym/48, -1, 1))
for r in (2, 4, 8, 16):
    J = (np.sin(r*t/2)/(r*np.sin(t/2)))**4
    print('A kernel r=%2d: r^3 sum k^2 = %.3f' % (r, 2*r**3*np.mean(J**2)/2))

# B. crystal with pins in a box with pinned faces: F - (number of free sites) f against W = sum (1+d)^-3, and the stresses
def crystal(L, extra):
    P = [p for p in itertools.product(range(L), repeat=3) if sum(p) % 2 == 0]
    ex = set(extra); free = [p for p in P if min(p) > 0 and max(p) < L-1 and p not in ex]
    idx = {p: i for i, p in enumerate(free)}; n = len(free); A = np.zeros((3*n, 3*n)); edges = []
    for p in free:
        i = idx[p]
        for b in S:
            q = tuple(x+y for x, y in zip(p, b)); j = idx.get(q)
            A[3*i:3*i+3, 3*i:3*i+3] += KB[b]
            if j is not None: A[3*i:3*i+3, 3*j:3*j+3] -= KB[b]
            if j is None or b in HALF: edges.append((i, j, b))
    X = np.array(free, float); d = np.minimum(X.min(1), L-1-X.max(1))
    if ex:
        E = np.array(sorted(ex), float); d = np.minimum(d, np.sqrt(((X[:, None]-E[None])**2).sum(2)).min(1))
    return n, A, edges, ((1+d)**-3.).sum()
def lattice_corr(n=48):    # E (D_b v)(D_b v)^T in the perfect crystal
    g = (np.arange(n)+.5)/n*2*np.pi; q = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
    I = np.linalg.inv(dyn(q))
    return {b: (2*(1-np.cos(q@np.array(b, float)))[:, None, None]*I).mean(0) for b in S}
CB = lattice_corr()
def report(name, L, extra):
    n, A, edges, W = crystal(L, extra)
    X = 1.5*n*np.log(2*np.pi)-np.linalg.slogdet(A)[1]/2-n*f; G = np.linalg.inv(A); a = b2 = 0.
    B = lambda i, j: G[3*i:3*i+3, 3*j:3*j+3]
    for i, j, b in edges:
        ii = B(i, i)
        if j is None: c, s = ii, -KB[b]@ii
        else:
            jj, ij = B(j, j), B(i, j); c = ii+jj-ij-ij.T; s = KB[b]@(jj-ii+ij.T.T-ij.T)  # E DU (v_i+v_j)^T with D = v_j - v_i
        a += ((c-CB[b])**2).sum(); b2 += (s**2).sum()
    print('B %-14s free %4d  W %6.2f  (F-nf)/W %7.4f  typeA/W %.4f  typeB/W %.4f' % (name, n, W, X/W, a/W, b2/W)); return X/W
for L in (7, 9, 11, 13): report('box %d' % L, L, [])
allp = [p for p in itertools.product(range(2, 11), repeat=3) if sum(p) % 2 == 0]
for k in (1, 4, 12, 40): report('random %d' % k, 13, [allp[i] for i in rng.choice(len(allp), k, replace=False)])
report('plate', 13, [p for p in itertools.product(range(3, 10), range(3, 10), [6]) if sum(p) % 2 == 0])

# C. two placements with the same outer sites: |D(Y-Z)|^2 / (S(Y)+S(Z)), Z = the lattice, Y = twist by an angle that depends on the radius
P = np.array([p for p in itertools.product(range(-9, 10), repeat=3) if sum(p) % 2 == 0], float)
key = {tuple(p): i for i, p in enumerate(P)}
E = np.array([(i, key[tuple(p+np.array(b))]) for i, p in enumerate(P) for b in HALF if tuple(p+np.array(b)) in key])
R = np.sqrt((P**2).sum(1)); worst = 0
for th in (0.1, 0.5, 1.0, 1.5):
    an = th*np.clip(1-R/8, 0, 1)**2*(1+2*R/8); Y = P.copy()
    Y[:, 0] = np.cos(an)*P[:, 0]-np.sin(an)*P[:, 1]; Y[:, 1] = np.sin(an)*P[:, 0]+np.cos(an)*P[:, 1]
    dy = Y[E[:, 1]]-Y[E[:, 0]]; dz = P[E[:, 1]]-P[E[:, 0]]
    q = ((dy-dz)**2).sum()/((np.sqrt((dy**2).sum(1))-2**.5)**2).sum(); worst = max(worst, q)
print('C two placements, twist up to 1.5 rad: largest ratio %.2f' % worst)

# D. two samples of six close-packed layers: which stackings have only even squared distances (nearest distance sqrt 2)
bad = []
for w in itertools.product('ABC', repeat=6):
    if w[0] != 'A' or any(x == y for x, y in zip(w, w[1:])): continue
    sh = {'A': 0, 'B': 1, 'C': 2}; a1 = np.array([1, 0])*2**.5; a2 = np.array([.5, 3**.5/2])*2**.5; h = 2/3**.5; pts = []
    for z, x in enumerate(w):
        for i in range(-3, 4):
            for j in range(-3, 4): pts.append([*(i*a1+j*a2+sh[x]*(a1+a2)/3), z*h])
    pts = np.array(pts); c = [p for p in pts if abs(p[0]) < 1e-9 and abs(p[1]) < 1e-9] or [pts[24]]
    d2 = ((pts[:, None]-pts[None])**2).sum(2); bad.append((np.abs(d2-2*np.round(d2/2)).max(), ''.join(w)))
good = [w for m, w in bad if m < 1e-6]
print('D stackings of six layers: %d, with only even squared distances: %d; smallest misfit of the others %.4f' % (len(bad), len(good), min(m for m, w in bad if m > 1e-6)))
print('RESULT done, %d MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

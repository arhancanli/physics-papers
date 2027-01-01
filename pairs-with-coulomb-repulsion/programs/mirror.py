# Reflections: hard-core bosons at density 1/2 with the static repulsion r t/|x-y| and static charges on small tori (dense matrices, t = 1, floating point).
import numpy as np, itertools, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish
from kernel import kernel
from math import erfc, exp, sqrt, pi
rng = np.random.default_rng(7)
class Torus:
    def __init__(self, S, mu):
        self.S = S; self.V = kernel(S, mu); self.x = list(itertools.product(*[range(s) for s in S])); self.ix = {x: i for i, x in enumerate(self.x)}; M = self.M = len(self.x)
        self.bonds = [(i, self.ix[tuple((x[k]+(k == j)) % S[k] for k in range(3))]) for i, x in enumerate(self.x) for j in range(3) if S[j] > 1]
        n = np.arange(2**M); self.occ = ((n[:, None] >> np.arange(M)) & 1); self.rho = 0.5-self.occ   # occ = hole; rho = electron charge relative to the background 1/2
        self.hops = []
        for (i, j) in self.bonds:
            k = np.nonzero(self.occ[:, i] != self.occ[:, j])[0]; self.hops.append((i, j, k, k ^ (1 << i) ^ (1 << j)))
    def hop(self, good=None):
        H = np.zeros((2**self.M,)*2)
        for (i, j, k, l) in self.hops:
            if good is None or (good[i] and good[j]): H[l, k] -= 1
        return H
    def W(self, r, good, stat):          # stat = list of (place, charge); site charge of good cells is rho
        M, V = self.M, self.V; K = np.array([[V(np.subtract(x, y)) for y in self.x] for x in self.x]); q = self.rho*np.array(good, float)
        e = 0.5*r*np.einsum('ni,ij,nj->n', q, K, q)
        if stat:
            P = np.array([p for p, _ in stat]); c = np.array([c for _, c in stat], float); KS = np.array([[V(x-p) for p in P] for x in np.array(self.x, float)])
            e = e+r*q@(KS@c)+0.5*r*c@np.array([[V(p-s) for s in P] for p in P])@c
        return e
def energy(T, r, X):                     # X[v] = (good, qv, (q1,q2,q3), (s1,s2,s3)); lowest energy over all boson numbers
    good = [c[0] for c in X]; st = []
    for v, c in enumerate(X):
        if not c[0]: st.append((np.array(T.x[v], float), c[1]))
        for j in range(3):
            if c[2][j]: st.append((np.array(T.x[v])+c[3][j]*np.eye(3)[j]/3, c[2][j]))
    fr = [i for i in range(T.M) if good[i]]; keep = np.nonzero((T.occ[:, [i for i in range(T.M) if not good[i]]] == 0).all(1))[0]
    H = T.hop(good)[np.ix_(keep, keep)]; return np.linalg.eigvalsh(H+np.diag(T.W(r, good, st)[keep]))[0]
def mir(c, i, sign=-1): return (c[0], sign*c[1], tuple(sign*q for q in c[2]), tuple(-s if j == i else s for j, s in enumerate(c[3])))
def reflect(T, X, i, a, side, sign=-1):  # planes at a-1/2 and a+S/2-1/2; side 0 keeps a..a+S/2-1
    h = T.S[i]//2; Y = list(X)
    for v, x in enumerate(T.x):
        u = (x[i]-a) % T.S[i]
        if (u < h) != (side == 0):
            m = list(x); m[i] = (a-1-(x[i]-a)) % T.S[i]; Y[v] = mir(X[T.ix[tuple(m)]], i, sign)
    return Y
def full(T, c, sign=-1):                 # all cells mirror images of each other, cell 0 has c
    out = []
    for x in T.x:
        d = c
        for i in range(3):
            if x[i] % 2: d = mir(d, i, sign)
        out.append(d)
    return out
def rnd(pb=.4, pq=.25):
    g = rng.random() > pb; return (g, 0 if g else rng.choice([-.5, .5, 1.5]), tuple(int(rng.choice([-1, 1, 2])) if rng.random() < pq else 0 for _ in range(3)), (1, 1, 1))
print("A. Algebra of one site: [rho,b] = +b, [b,b*] = 2 rho, [X,Y] = i rho:", end=" ")
b = np.array([[0, 1.], [0, 0]]); rho = np.diag([.5, -.5]); X = (b+b.T)/2; Y = (b-b.T)/2j
al = [np.allclose(rho@b-b@rho, b), np.allclose(b@b.T-b.T@b, 2*rho), np.allclose(X@Y-Y@X, 1j*rho)]; print(al); check('algebra of one site', all(al))
print("B. Kernel: places v and v+e_j/3, planes x_i = -1/2 and S/2-1/2; smallest eigenvalue of V(x_a - mirror x_b) relative to the largest")
for S, mu in (((4, 4, 4), .05), ((6, 4, 2), .3), ((4, 4, 4), 1.5)):
    V = kernel(S, mu); pts = [np.array(x)+d for x in itertools.product(*[range(s) for s in S]) if x[0] < S[0]//2 for d in np.vstack([np.zeros(3), np.eye(3)/3])]
    pts = [pts[i] for i in rng.permutation(len(pts))[:90]]
    K = np.array([[V(p-np.array([-1-q[0], q[1], q[2]])) for q in pts] for p in pts]); w = np.linalg.eigvalsh(K); c = 4*pi/mu**2/np.prod(S); w2 = np.linalg.eigvalsh(K-c)
    print("  S", S, "mu", mu, "min/max %.1e" % (w[0]/w[-1]), "| control, mode p = 0 taken out (Ewald's sum): min %.3f max %.3f" % (w2[0], w2[-1])); check("kernel positive between mirror images", w[0] > -1e-9*w[-1]); check("kernel without its mode p = 0 positive", w2[0] < -1, True)
print("C. Mirror inequality and chessboard with static charges, torus 2x2x2, 60 random data each (violations)")
T = Torus((2, 2, 2), 1.); M = T.M
for name, r, sign in (("repulsion r=1", 1., -1), ("repulsion r=5", 5., -1), ("CONTROL attraction r=-1", -1., -1), ("CONTROL mirror charge with the same sign, r=1", 1., 1)):
    bad = badc = 0; worst = 9; memo = {}
    for _ in range(60):
        D = [rnd() for _ in range(M)]; e = energy(T, r, D)
        for i in range(3):
            a = sum(energy(T, r, reflect(T, D, i, 0, s, sign)) for s in (0, 1))/2; bad += e < a-1e-9; worst = min(worst, e-a)
        def eps(c):
            if c not in memo: memo[c] = energy(T, r, full(T, c, sign))/M
            return memo[c]
        badc += e < sum(eps(c) for c in D)-1e-9
    print("  %-48s mirror %3d of 180, smallest difference %8.3f ; chessboard %2d of 60" % (name, bad, worst, badc)); check("mirror inequality and chessboard, "+name.replace("CONTROL ", ""), bad+badc == 0 if name[0] == "r" else bad > 100 and badc > 20, name[0] != "r")
print("D. Density of holes not 1/2: background changed by h at every site (a static charge that is the SAME at every site). E(h) against its two mirror images with the SAME h, one site blocked")
def eoff(T, r, h, good):                 # h = list of static site charges added to rho
    K = np.array([[T.V(np.subtract(x, y)) for y in T.x] for x in T.x]); q = T.rho*np.array(good, float)+np.array(h); keep = np.nonzero((T.occ[:, [i for i in range(T.M) if not good[i]]] == 0).all(1))[0]
    return np.linalg.eigvalsh(T.hop(good)[np.ix_(keep, keep)]+np.diag(0.5*r*np.einsum('ni,ij,nj->n', q, K, q)[keep]))[0]
for h in (0., .25, .5):
    viol = n = 0
    for _ in range(40):
        g = [rng.random() > .4 for _ in range(M)]
        for i in range(3):
            e = eoff(T, 2., [h]*M, g); mm = 0
            for s in (0, 1):
                D = reflect(T, [(x, 0, (0, 0, 0), (1, 1, 1)) for x in g], i, 0, s); mm += eoff(T, 2., [h]*M, [c[0] for c in D])/2
            viol += e < mm-1e-9; n += 1
    print("  h = %.2f: violations %d of %d" % (h, viol, n)); check("mirror inequality with the background changed by %.2f" % h, viol == 0 if h == 0 else viol > 0, h > 0)
finish()

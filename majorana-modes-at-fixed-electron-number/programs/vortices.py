"""vortices.py: the unpaired electrons in a given Z2 field: number of small levels, a whole exchange, and the decisive lemma for the coupling to the holes
(a neutral space of dimension 2n for every path of the holes).  Floating point; no part of a proof.  Needs numpy and scipy."""
import resource, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
rng = np.random.default_rng(7); bad = []
def check(name, value, limit, above=False):
    ok = (value > limit) if above else (value < limit)
    if not ok: bad.append(name)
    print(f"  {'ok  ' if ok else 'BAD '} {name}: {value:.3g} ({'must be above' if above else 'must be below'} {limit:g})")
tz = np.diag([1., -1.]).astype(complex); tx = np.array([[0, 1], [1, 0]], complex); ty = np.array([[0, -1j], [1j, 0]])
Mx, My = (tz-1j*tx)/2, (tz-1j*ty)/2
W = np.array([[1, 1], [-1j, 1j]])/np.sqrt(2)                 # (a, a*) -> two real Majorana modes: h becomes i times a real antisymmetric matrix
maj = lambda X: W@X@W.conj().T
class Torus:
    """sites (x,y); bond (x,y,0) goes to (x+1,y), bond (x,y,1) to (x,y+1); the face (x,y) has the corner (x,y) at its lower left"""
    def __init__(self, L1, L2, m=1.0): self.L, self.N, self.m, self.s = (L1, L2), L1*L2, m, np.ones((L1, L2, 2))
    def i(self, x, y): return (x % self.L[0])*self.L[1]+y % self.L[1]
    def faces(self): s = self.s; return s[:, :, 0]*np.roll(s[:, :, 1], -1, 0)*np.roll(s[:, :, 0], -1, 1)*s[:, :, 1]
    def pair(self, x, y, d):
        """two vortices, in the faces (x,y) and (x+d,y): a cut of d vertical bonds"""
        for k in range(1, d+1): self.s[(x+k) % self.L[0], y, 1] *= -1
    def real(self, extra=None):
        """the real antisymmetric matrix a with h = i a (sparse); extra: dictionary {(i,j): 2x2 block of h}, hermitian closure included here"""
        R, C, D = [], [], []
        def add(i, j, X):
            X = maj(X)
            for p in range(2):
                for q in range(2): R.append(2*i+p); C.append(2*j+q); D.append(X[p, q])
        for x in range(self.L[0]):
            for y in range(self.L[1]):
                r = self.i(x, y); add(r, r, self.m*tz)
                for mu, M, r2 in ((0, Mx, self.i(x+1, y)), (1, My, self.i(x, y+1))): z = self.s[x, y, mu]; add(r2, r, z*M); add(r, r2, z*M.conj().T)
        a = sp.csc_matrix((D, (R, C)), shape=(2*self.N,)*2)
        assert abs(a.real).max() < 1e-12; return a.imag.tocsc()
def small(T, k=8): e = np.linalg.eigvalsh(1j*T.real().toarray()); e = np.sort(np.abs(e)); return int((e < .5).sum()), e[:k]

print("1. Number of one-particle levels below 1/2 on a 16 x 16 torus (gap 1); 2n such levels mean 2^(n-1) low levels for each parity")
def count(m, pairs):
    T = Torus(16, 16, m)
    for p in pairs: T.pair(*p)
    return small(T)
P1, P2 = [(2, 4, 8)], [(2, 4, 8), (2, 12, 8)]
for name, m, pairs, want in (("two tubes with visons", 1, P1, 2), ("four tubes with visons", 1, P2, 4), ("CONTROL tubes without visons, or tubes h/e, or no tube", 1, [], 0), ("CONTROL trivial phase (m=3), four tubes with visons", 3, P2, 0)):
    c, e = count(m, pairs); print("   ", name, c, " largest small level / first gap:", "%.1e" % (e[want-1] if want else 0), "%.3f" % e[want]); check(name+": levels minus expected", abs(c-want), .5)
T = Torus(16, 16); T.s[5, 5, 1] = -1; T.s[3, 9, 0] = -1; check("number of visons on a torus is even (product of all faces minus 1)", abs(np.prod(T.faces())-1), .5)

print("2. Exchange of two of four vortices on a 20 x 20 torus, transport of the four small levels")
def low(a, X, eps=1e-3, it=4):
    lu = sl.splu((a.T@a+eps*sp.identity(a.shape[0])).tocsc())
    for _ in range(it): X = np.linalg.qr(lu.solve(X))[0]
    return X
def exchange(m=1.0, steps=6):
    T = Torus(20, 20, m); d = 8; T.pair(1, 4, d); T.pair(1, 14, d); a = T.real(); s0 = T.s.copy()
    pos = [(1, 4), (1+d, 4), (1, 14), (1+d, 14)]; X = low(a, rng.normal(size=(2*T.N, 4)))
    G = np.array([[np.exp(-.6*max(min(abs(x-p-.5), 20-abs(x-p-.5)), min(abs(y-q-.5), 20-abs(y-q-.5)))) for x in range(20) for y in range(20) for _ in (0, 1)] for p, q in pos]).T
    F = np.array([np.linalg.eigh(X.T@(G[:, j:j+1]*X))[1][:, -1] for j in range(4)]).T; X = X@np.linalg.qr(F)[0]; X0 = X.copy()
    def move(x, y, mu):
        nonlocal X
        z = T.s[x % 20, y % 20, mu]
        for c in np.linspace(1, -1, steps+1)[1:]:
            T.s[x % 20, y % 20, mu] = c*z; Y = low(T.real(), X); u, _, v = np.linalg.svd(Y.T@X); X = Y@(u@v)      # parallel transport by projections
    for k in range(5): move(1, 4+1+k, 0)                     # vortex 0 goes up five faces
    for k in range(d): move(1+1+k, 9, 1)                     # to the right
    for k in range(d): move(1+d-k, 4, 1)                     # vortex 1 goes to the left along the lower row
    for k in range(5): move(1+d, 9-k, 0)                     # vortex 0 goes down
    g = (T.s*s0); G = np.zeros((20, 20)); G[0, 0] = 1                                                            # gauge transformation that brings the signs back
    todo = [(0, 0)]
    while todo:
        x, y = todo.pop()
        for X2, Y2, b in (((x+1) % 20, y, g[x, y, 0]), ((x-1) % 20, y, g[x-1, y, 0]), (x, (y+1) % 20, g[x, y, 1]), (x, (y-1) % 20, g[x, y-1, 1])):
            if G[X2, Y2] == 0: G[X2, Y2] = G[x, y]*np.sign(b); todo.append((X2, Y2))
    gg = np.repeat(G.ravel(), 2); final = abs(sp.diags(gg)@T.real()@sp.diags(gg)-a).max()
    return X0.T@(gg[:, None]*X), final, int((G < 0).sum())
R, back, ns = exchange(); print("    enclosed sites", min(ns, 400-ns)); print("   ", np.array2string(R, precision=3, suppress_small=True).replace("\n", "\n    "))
check("Hamiltonian comes back after the sign change on the enclosed sites", back, 1e-12); check("determinant minus 1", abs(np.linalg.det(R)-1), 1e-6)
j = np.abs(R).argmax(0); Pi = np.zeros((4, 4)); Pi[j, range(4)] = np.sign(R[j, range(4)]); check("distance to a signed permutation", np.linalg.norm(R-Pi, 2), .1)
check("the two exchanged modes are swapped with a relative minus sign (0 = yes)", abs(Pi[1, 0]*Pi[0, 1]+1)+abs(Pi[2, 2]-1)+abs(Pi[3, 3]-1), 1e-9)
b1 = np.array([[1, -1j], [-1j, 1]])/np.sqrt(2); b2 = np.diag([np.exp(-1j*np.pi/4), np.exp(1j*np.pi/4)]); K = b1@b2@np.linalg.inv(b2@b1)
check("two neighbouring exchanges: smallest distance of the two orders over all phases", min(np.linalg.norm(K-np.exp(1j*x)*np.eye(2), 2) for x in np.linspace(0, 2*np.pi, 721)), .9, True)

print("3. Neutral space for a random history of the holes (imaginary time, couplings that change at random in space and time)")
def history(d, lam, m=1.0, string=0.0, wrong=0.0, L=(24, 6), span=12, dt=.5, inner=8, seed=1):
    r = np.random.default_rng(seed); T = Torus(*L, m); T.pair(3, 2, d); a = T.real().toarray(); n2 = a.shape[0]; e, U = np.linalg.eigh(1j*a); z = np.argsort(np.abs(e))[:2]; P0 = (U[:, z]@U[:, z].conj().T).real
    dist = lambda p: np.array([max(min(abs(x-p-.5), L[0]-abs(x-p-.5)), 0) for x in range(L[0]) for y in range(L[1]) for _ in (0, 1)])
    Psi = np.linalg.eigh(P0)[1][:, -2:]; v = np.linalg.eigh(Psi.T@(dist(3)[:, None]*Psi))[1]; Psi = Psi@v          # real, localized at the two vortices
    off = np.abs(a) > 0; steps = 2*span+inner; S = []
    for k in range(steps):
        D = np.triu(r.uniform(-1, 1, a.shape)*off, 1); D = lam*(D-D.T); h = 1j*(a+D)
        if string: h = h+string*1j*(np.outer(Psi[:, 0], Psi[:, 1])-np.outer(Psi[:, 1], Psi[:, 0]))
        if wrong: h = h+wrong*np.diag(r.uniform(0, 1, n2))
        w, V = np.linalg.eigh(h); S.append((V*np.exp(-dt*w))@V.conj().T)
    dim = n2//2+1 if m < 2 else n2//2
    def run(Q, mats, inv):
        for s in mats: Q = np.linalg.qr(np.linalg.solve(s, Q) if inv else s@Q)[0]
        return Q
    o = np.argsort(e); start = lambda sgn: U[:, o[-dim:]] if sgn > 0 else U[:, o[:dim]]
    # forward tame solutions attract under the backward flow, backward tame ones under the forward flow
    th = []
    for at in (span, span+inner):
        A = run(start(1), S[:at-1:-1], True); B = run(start(-1), S[:at], False); u, c, v = np.linalg.svd(A.conj().T@B); num = int((c > 1-1e-9).sum())
        if num != 2: return num, None, None, None
        X = A@u[:, :2]; X = X@np.linalg.inv(Psi.T@X); g = X.T@X; w, V = np.linalg.eig(g); th.append(X@(V*w**-.5)@np.linalg.inv(V))
    Y = th[0]
    for s in S[span:span+inner]: Y = s@Y
    R = th[1].T@Y; return 2, R, np.linalg.norm(Y-th[1]@R), np.linalg.norm(th[0]-Psi, 2)
res = []
for d in (3, 5, 7, 9, 11):
    num, R, inv, dress = history(d, .25); res.append(np.linalg.norm(R-np.eye(2), 2)); print(f"    distance {d:2d}: change of the two modes in time 4: {res[-1]:.2e}   R^T R - 1: {np.linalg.norm(R.T@R-np.eye(2)):.1e}   dressing {dress:.2f}   invariance {inv:.1e}")
    if inv > 1e-6 or np.linalg.norm(R.T@R-np.eye(2)) > 1e-6: bad.append("neutral space")
check("change at distance 11 over change at distance 3", res[-1]/res[0], .02); check("coupling is not small: dressing of the modes", dress, .05, True)
s = history(11, .25, string=.1)[1]; check("CONTROL: a term that joins the two distant modes", np.linalg.norm(s-np.eye(2), 2), .03, True)
x = history(11, .25, wrong=.1)[1]; check("CONTROL: a term that does not respect a -> a* (the modes gain or lose weight)", np.linalg.norm(x-np.eye(2), 2), .03, True)
check("CONTROL: trivial phase, number of neutral directions", history(11, .1, m=3.0)[0], .5)
pk = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
print(f"peak memory {pk:.0f} MB"); print("ALL PASSED" if not bad else "FAILED: "+"; ".join(bad)); sys.exit(1 if bad else 0)

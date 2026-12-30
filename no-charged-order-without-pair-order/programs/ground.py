# Program 3: ground states with a fixed number (m,m) of electrons (Theorem 4). A state is a matrix (configurations of the up electrons x configurations of the down electrons).
# usage: ground.py test SEED | ground.py neighbours (control: attraction between neighbours; must FAIL) | ground.py figure OUT.csv
import sys, math, itertools
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def ring(n): return -np.array([[1.*((x-y) % n in (1, n-1)) for x in range(n)] for y in range(n)])
def torus(l): return -np.array([[1.*((a//l == b//l and (a-b) % l in (1, l-1)) or (a % l == b % l and (a//l-b//l) % l in (1, l-1))) for a in range(l*l)] for b in range(l*l)])
class Leg:
    def __init__(s, n): s.n = n; s.st = {m: [sum(1 << i for i in c) for c in itertools.combinations(range(n), m)] for m in range(n+1)}; s.ix = {m: {c: i for i, c in enumerate(v)} for m, v in s.st.items()}; s.mem = {}
    def a(s, x, m):                         # annihilator, m -> m-1 particles, sparse
        if (x, m) not in s.mem:
            col = [i for i, c in enumerate(s.st[m]) if c >> x & 1]; row = [s.ix[m-1][s.st[m][i] ^ (1 << x)] for i in col]
            s.mem[x, m] = sp.csr_matrix(([(-1.)**bin(s.st[m][i] & ((1 << x)-1)).count("1") for i in col], (row, col)), shape=(len(s.st[m-1]), len(s.st[m])))
        return s.mem[x, m]
    def word(s, W, X, m):                   # a*_W a_X on m particles
        M = sp.identity(len(s.st[m]), format="csr")
        for x in reversed(X): M = s.a(x, m) @ M; m -= 1
        for x in reversed(W): M = s.a(x, m+1).T @ M; m += 1
        return M, m
def ground(leg, A, U, m, W=None):
    n = leg.n; K = sum(A[x, y]*(leg.a(x, m).T @ leg.a(y, m)) for x in range(n) for y in range(n) if A[x, y]); K = sp.csr_matrix(K); d = K.shape[0]
    occ = np.array([[c >> x & 1 for x in range(n)] for c in leg.st[m]], float); D = -(occ*U) @ occ.T
    if W is not None: tot = occ[:, None, :]+occ[None, :, :]; D -= .5*np.einsum('ijx,xy,ijy->ij', tot, W, tot)
    f = lambda v: (lambda R: (K @ R+(K @ R.T).T+D*R).ravel())(v.reshape(d, d)); e, v = sla.eigsh(sla.LinearOperator((d*d, d*d), matvec=f, dtype=float), k=1, which='SA', v0=np.eye(d).ravel(), tol=1e-12); return e[0], v[:, 0].reshape(d, d)
class State:
    def __init__(s, leg, R, m): s.leg, s.R, s.m, s.v = leg, R, m, {}
    def ap(s, W1, X1, w1, x1):              # O_1 applied to the state
        key = (tuple(W1), tuple(X1), tuple(w1), tuple(x1))
        if key not in s.v: s.v[key] = s.leg.word(W1, X1, s.m)[0] @ s.R @ s.leg.word(w1, x1, s.m)[0].T
        return s.v[key]
    def cor(s, a, b): return float(np.sum(s.ap(*a)*s.ap(*b)))
    def G(s, y, x): return s.cor(((), (y,), (), (y,)), ((), (x,), (), (x,)))
    def Gc(s, y, x): return s.cor(((y,), (), (y,), ()), ((x,), (), (x,), ())) if s.m < s.leg.n else 0.
def quotient3(st, up, dn):
    (W1, X1, W2, X2), (w1, x1, w2, x2) = up, dn; l = abs(st.cor((W2, X2, w2, x2), (W1, X1, w1, x1))); r = 1.
    for a, b, c, d in (up, dn):
        eps = max([st.G(y, x) for y in d for x in b]+[st.Gc(y, x) for y in c for x in a]+[0.]); K = len(b)+len(c); p = abs(len(b)-len(a)); r *= (K**K if K else 1)*(min(eps, 1.)**p if p else 1.)
    return l, math.sqrt(r)
def test(seed):
    rng = np.random.default_rng(seed); q1 = q3 = 0.; cnt = 0
    for n, m, rep in ((5, 2, 12), (5, 3, 12), (6, 3, 12), (8, 4, 3)):
        leg = Leg(n)
        for t in range(rep):
            A = rng.normal(size=(n, n)); A = (A+A.T)/2; U = rng.uniform(.1, rng.choice([1, 5, 15]), size=n); st = State(leg, ground(leg, A, U, m)[1], m); f, g = rng.exponential(size=(2, n)); P = [st.R]; Q = [st.R]; mm = [1.]
            for k in range(m, 0, -1):
                for V, h in ((P, f), (Q, g)): V.append(sum(h[x]*(leg.a(x, k) @ V[-1] @ leg.a(x, k).T) for x in range(n)))
                mm.append(float(np.sum(P[-1]*Q[-1])))
            r = m                           # at most m pairs can be removed: at most m factors
            for k in range(2, m+1): q1 = max(q1, mm[k]/(math.factorial(k)*math.prod(1-j/r for j in range(k))*mm[1]**k))
            for _ in range(40):
                S = []
                for _s in (0, 1):
                    p = int(rng.integers(-2, 3)); a, b = (int(rng.integers(max(0, -p), 3-max(0, p))) for _ in (0, 1)); S.append([tuple(int(z) for z in rng.choice(n, k, replace=False)) for k in (a, a+p, b, b+p)])
                if any(len(X) > m or m-len(X)+len(W) > n for s_ in S for W, X in (s_[:2], s_[2:])): continue
                l, b = quotient3(st, *S); q3 = max(q3, l/b if b > 1e-11 else 0.); cnt += 1
    print("ground states with fixed numbers, 5 to 8 sites: k pairs, largest quotient %.4f; Theorem 3, %d cases, largest quotient %.4f" % (q1, cnt, q3)); print("RESULT", "OK" if max(q1, q3) <= 1+1e-9 else "VIOLATION")
def neighbours():
    leg = Leg(6); bad = False
    for W in (0., 1., 2., 4.):
        st = State(leg, ground(leg, ring(6), np.full(6, 4.), 2, W*(ring(6) != 0))[1], 2); X, Y = (0, 1), (3, 4); l = st.cor(((), Y, (), Y), ((), X, (), X)); g = [[st.G(y, x) for x in X] for y in Y]; r = 2*(g[0][0]*g[1][1]+g[0][1]*g[1][0])
        print("ring of 6, 2 pairs, U = 4, neighbour attraction W = %g: quartet (0,1) -> (3,4) %.3e, bound %.3e, quotient %.3g" % (W, l, r, l/r)); bad = bad or (W > 0 and l > r)
        if W == 0 and l > r: print("RESULT FAILED: violated without neighbour attraction"); return
    print("RESULT", "VIOLATION" if bad else "OK")
def figure(out):
    n = 12; m = 3; leg = Leg(n); rng = np.random.default_rng(5); rows = []
    for U, dis in ((1., 0.), (4., 0.), (4., 3.), (8., 6.)):
        st = State(leg, ground(leg, ring(n)+np.diag(dis*rng.uniform(-1, 1, n)), np.full(n, U), m)[1], m); G = np.array([[st.G(y, x) for x in range(n)] for y in range(n)])
        for x in range(n):
            for y in range(n):
                x1, y1 = (x+1) % n, (y+1) % n
                if len({x, x1, y, y1}) < 4: continue
                eps = max(G[y, x], G[y1, x], G[y, x1], G[y1, x1]); one = abs(st.cor(((), (y,), (), ()), ((), (x,), (), ()))); sing = lambda z, z1: st.ap((), (z,), (), (z1,))+st.ap((), (z1,), (), (z,))
                s = abs(np.sum(sing(y, y1)*sing(x, x1))); t = abs(st.cor(((), (y, y1), (), ()), ((), (x, x1), (), ()))); q = st.cor(((), (y, y1), (), (y, y1)), ((), (x, x1), (), (x, x1))); f = abs(st.cor(((y,), (), (), (y,)), ((x,), (), (), (x,))))
                rows.append((U, dis, x, y, G[y, x], eps, one, s/4, t/2, f, q/4)); assert one**2 <= G[y, x]*(1+1e-6)+1e-13 and s/4 <= eps*(1+1e-6)+1e-13 and t/2 <= eps*(1+1e-6)+1e-13 and f <= G[y, x]*(1+1e-6)+1e-13 and q/4 <= eps**2*(1+1e-6)+1e-13
    np.savetxt(out, np.array(rows), delimiter=",", header="U,disorder,x,y,G(y,x),eps,|<c*c>|,|bond singlet|/4,|triplet|/2,|spin flip|,quartet/4", fmt="%.6e"); print("RESULT OK points %d" % len(rows))
if __name__ == "__main__":
    k = sys.argv[1]; test(int(sys.argv[2])) if k == "test" else (neighbours() if k == "neighbours" else figure(sys.argv[2]))

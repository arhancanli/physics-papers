"""Theorems 1 to 3 on 3 rungs, layers without double occupancy, random time-reversal invariant layers with spin-orbit hopping.  Floating point.
The energies come from the two-layer matrix (Kronecker products), not from the matrix form used in the proofs.  Controls must fail."""
import sys, itertools, numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); n = 3
st = [s for s in itertools.product((0, 1, 2), repeat=n)]; ix = {s: i for i, s in enumerate(st)}; D = len(st); num = np.array([sum(x > 0 for x in s) for s in st])
def cc(x, s, y, r):                  # c*_{x s} c_{y r}, s, r in {1: up, 2: down}, without double occupancy
    M = np.zeros((D, D))
    for c in st:
        if c[y] == r and (c[x] == 0 or x == y):
            d = list(c); d[y] = 0; a = sum(m > 0 for m in d[:y]); b = sum(m > 0 for m in d[:x]); d[x] = s; M[ix[tuple(d)], ix[c]] = (-1)**(a+b)
    return M
C = {(x, s, y, r): cc(x, s, y, r) for x in range(n) for y in range(n) for s in (1, 2) for r in (1, 2)}
N = [C[x, 1, x, 1]+C[x, 2, x, 2] for x in range(n)]; SP = [[(C[x, 1, x, 2]+C[x, 2, x, 1])/2, (C[x, 1, x, 2]-C[x, 2, x, 1])/2j, (C[x, 1, x, 1]-C[x, 2, x, 2])/2] for x in range(n)]
tau = np.zeros((D, D))               # time reversal T = tau K
for c in st: tau[ix[tuple((0, 2, 1)[a] for a in c)], ix[c]] = (-1)**sum(a == 2 for a in c)
T = lambda O: tau@O.conj()@tau.T
assert all(np.allclose(T(S), -S) for p in SP for S in p) and all(np.allclose(T(m), m) for m in N)
sec = [np.nonzero(num == k)[0] for k in range(n+1)]; cut = lambda O, a: O[np.ix_(sec[a], sec[a])]
def layer(so=1.):
    h = np.zeros((D, D), complex)
    for x, y in itertools.combinations(range(n), 2):
        k = rng.normal()*(C[x, 1, y, 1]+C[x, 2, y, 2])+so*1j*rng.normal()*(C[x, 1, y, 1]-C[x, 2, y, 2])+so*rng.normal()*(C[x, 1, y, 2]-C[x, 2, y, 1]); h += k+k.conj().T
        h += rng.normal()*sum(S@R for S, R in zip(SP[x], SP[y]))+rng.normal()*N[x]@N[y]
    h += sum(rng.normal()*m for m in N); assert np.allclose(T(h), h) and np.allclose(h, h.conj().T); return h
def two(h1, h2, J, W, a, b):
    H = np.kron(cut(h1, a), np.eye(len(sec[b])))+np.kron(np.eye(len(sec[a])), cut(h2, b))
    for x in range(n): H = H+J[x]*sum(np.kron(cut(S, a), cut(S, b)) for S in SP[x])+W[x]*np.kron(cut(N[x], a), cut(N[x], b))
    return H
def ground(h1, h2, J, W, a, b):
    e, v = np.linalg.eigh(two(h1, h2, J, W, a, b)); return e[0], v[:, 0].reshape(len(sec[a]), len(sec[b]))@tau[np.ix_(sec[b], sec[b])], v[:, 0]
power = lambda A, p: (lambda e, v: (v*np.maximum(e, 1e-300)**p)@v.conj().T)(*np.linalg.eigh((A+A.conj().T)/2))
def definite(M): z = np.trace(M); M = M*abs(z)/z; return (M+M.conj().T)/2
def theorem1(J, W, h):
    low = 9.
    for a in range(1, n+1):
        for b in range(a, n+1):
            e, M, v = ground(h, h, J, W, a, b); ea, eb = ground(h, h, J, W, a, a)[0], ground(h, h, J, W, b, b)[0]
            vec = [(v.conj()@(np.kron(sum(cut(SP[x][k], a) for x in range(n)), np.eye(len(sec[b])))+np.kron(np.eye(len(sec[a])), sum(cut(SP[x][k], b) for x in range(n))))@v).real for k in range(3)]
            low = min(low, 2*e-ea-eb-sum(z*z for z in vec)/sum(1/J)-(a-b)**2/sum(1/abs(W)))
    return low
def theorem2(J, W, h1, h2, a, b):    # M: a electrons above, b below; Om for (b,b); Psi for (a,a)
    e, M, _ = ground(h1, h2, J, W, a, b); e0, Om, _ = ground(h1, h2, J, W, b, b); e2, Ps, _ = ground(h1, h2, J, W, a, a); Om, Ps = definite(Om), definite(Ps)
    i = np.linalg.inv(Om); X = M@i@M.conj().T; O = [(np.sqrt(J[x])*S) for x in range(n) for S in SP[x]]+[np.sqrt(-W[x])*N[x] for x in range(n)]
    HX = cut(h1, a)@X+X@cut(h1, a)-sum(cut(o, a)@X@cut(o, a) for o in O); Ds = [cut(o, a)@M@power(Om, -.5)-M@i@cut(o, b)@power(Om, .5) for o in O]; R = sum(d@d.conj().T for d in Ds)
    return np.abs(HX-(2*e-e0)*X+R).max()/np.abs(R).max(), (2*e-e0-e2)-(np.trace(Ps@R)/np.trace(Ps@X)).real, 2*e-e0-e2
def theorem3(J, W, h, a, beta):      # smallest margin of P >= 2 G^2 (x != y; layers without spin-orbit terms) and of the bound on every other pair
    H = two(h, h, J, W, a, a); e, v = np.linalg.eigh(H); p = np.exp(-beta*(e-e[0])); rho = (v*(p/p.sum()))@v.conj().T
    av = lambda A, B: np.trace(rho@np.kron(cut(A, a), cut(B, a))); P = {(x, y): sum(av(C[x, s, y, r], T(C[x, s, y, r])) for s in (1, 2) for r in (1, 2)).real for x in range(n) for y in range(n)}; I = np.eye(D)
    m1 = min(P[x, y]-2*abs(av(C[x, 1, y, 1], I))**2 for x in range(n) for y in range(n) if x != y); K = list(C)
    m2 = min(P[k[0], k[2]]*P[l[0], l[2]]-abs(av(C[k], C[l]))**2 for k in K for l in K if k[0] != k[2] and l[0] != l[2]); return m1, m2
if __name__ == '__main__':
    ok = True; J = lambda: rng.uniform(.2, 2, n); W = lambda: -rng.uniform(.05, .6, n)
    low = min(theorem1(J(), W(), layer()) for _ in range(40)); ctl = min(theorem1(J(), -4*W(), layer()) for _ in range(40)); print('Theorem 1, smallest margin %.1e | control, repulsion between the layers: %.2f' % (low, ctl)); ok &= low > -1e-9 and ctl < -.01
    r = [theorem2(J(), W(), h, h, a, b) for h in [layer() for _ in range(8)] for a, b in ((1, 2), (2, 3), (1, 3))]; print('Theorem 2, operator identity %.1e, binding formula %.1e, bindings from %.3f' % (max(x[0] for x in r), max(abs(x[1]) for x in r), min(x[2] for x in r))); ok &= max(max(x[0], abs(x[1])) for x in r) < 1e-6
    c = min(theorem2(J(), W(), layer(), layer(), 1, 2)[0] for _ in range(4)); print('   control, two different layers: error %.2f' % c); ok &= c > 1e-3
    r = [theorem3(J(), W(), layer(0.), 2, b) for b in (.3, 2., 60.) for _ in range(3)]; print('Theorem 3, smallest margins %.1e and %.1e' % tuple(min(x[k] for x in r) for k in (0, 1))); ok &= min(min(x) for x in r) > -1e-9
    r = [theorem3(-J(), -W(), layer(0.), 2, b) for b in (2., 60.) for _ in range(4)]; print('   control, signs of J and W reversed: %.3f' % min(min(x) for x in r)); ok &= min(min(x) for x in r) < -1e-3
    print('IDENTITIES', 'CONFIRMED' if ok else 'NOT CONFIRMED'); sys.exit(not ok)

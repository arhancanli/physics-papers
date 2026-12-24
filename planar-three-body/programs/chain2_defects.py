"""Chain 2, first step: the defects C0-C4 and the relations C6 in exact integer arithmetic (python-flint). No code is shared with chain 1.
Every function on T^3 is i^t * 2^-B * sum a_k e_k + (anything of l1 norm <= 2^-B r), a_k integers. Products are exact integer convolutions (Kronecker substitution); cutting and rounding go into r.
x/|x|^3 is found from an approximate inverse v of |x| (Lemma 6) and a recursion for its derivatives in I. No floating-point number is used in a bound (only in guesses).

usage: python chain2_defects.py family.bin OUT.json M0 M1 M2 M3 M4 [degree0]     boxes as k,u,p : working box of the degree n part of the equations; degree0: only C0 (controls)"""
import numpy as np, sys, itertools, time, math, hashlib, json, resource
from flint import fmpz_poly, fmpz, arb, ctx
t0 = time.time()
fn, OUT = sys.argv[1:3]
BX = [tuple((int(x) for x in a.split(','))) for a in sys.argv[3:8]]
ONLY0 = sys.argv[8:] == ['degree0']
B = 120
ONE = 1 << B
ctx.prec = 400
h_ = hashlib.sha256()
with open(fn, 'rb') as f_:
    while (b_ := f_.read(1 << 22)):
        h_.update(b_)
print('family.bin sha256', h_.hexdigest(), 'boxes', BX)
def say(*a):
    print(*a, '[%.0fs %.2fGB]' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1000000000.0 if sys.platform == 'darwin' else 1000000.0)))
    sys.stdout.flush()
# ceiling division
cd = lambda a, b: -(-a // b)
# exact dyadic number -> floor(x 2^b)
def toint(x, b=B):
    m, e = math.frexp(x)
    m = int(m * 2 ** 53)
    s = e - 53 + b
    return m << s if s >= 0 else m >> -s
class F:
    __slots__ = ('a', 'r', 't', 'c', 'n')
    def __init__(s, a, r=0, t=0):
        s.a = a
        s.r = int(r)
        s.t = t
        s.c = {}
        s.n = None
    @property
    def M(s):
        return tuple((q // 2 for q in s.a.shape))
    def l1(s):
        if s.n is None:
            s.n = int(abs(s.a).sum())
        return s.n
    def tot(s):
        return s.l1() + s.r
    def poly(s, W):
        if W not in s.c:
            K, U, P = s.a.shape
            z = np.zeros((K, W[0], W[1]), object)
            z[:, :U, :P] = s.a
            s.c[W] = fmpz_poly(z.ravel().tolist())
        return s.c[W]
    def conj(s):
        return F((-1 if s.t else 1) * s.a[::-1, ::-1, ::-1], s.r, s.t)
    def __add__(s, o):
        assert s.t == o.t and s.a.shape == o.a.shape
        return F(s.a + o.a, s.r + o.r, s.t)
    def __sub__(s, o):
        assert s.t == o.t and s.a.shape == o.a.shape
        return F(s.a - o.a, s.r + o.r, s.t)
    # q: integer, factor q/2^B
    def scale(s, q):
        return F(s.a * q >> B, cd(s.r * abs(q), ONE) + s.a.size, s.t)
# a integer array with l1 radius r, both divided by div; cut to the box M
def cut(a, M, div, r=0, t=0, re=False):
    if re:
        a = a + (-1 if t else 1) * a[::-1, ::-1, ::-1]
        div *= 2
        r *= 2
    c = [q // 2 for q in a.shape]
    m = [min(x, y) for x, y in zip(c, M)]
    i = a[tuple((slice(x - y, x + y + 1) for x, y in zip(c, m)))]
    tail = int(abs(a).sum()) - int(abs(i).sum()) if m != c else 0
    o = np.zeros([2 * x + 1 for x in M], object)
    o[tuple((slice(x - y, x + y + 1) for x, y in zip(M, m)))] = i // div
    return F(o, cd(r + tail, div) + i.size, t)
NP = [0]
# sum of c*f*g, all f,g on the same box; divided by den, cut to M
def sumprod(T, M, den=1, re=False):
    A = T[0][1].a.shape
    W = (2 * A[1] - 1, 2 * A[2] - 1)
    acc = None
    r = 0
    t = (T[0][1].t + T[0][2].t) % 2
    for c, f, g in T:
        assert (f.t + g.t) % 2 == t and f.a.shape == g.a.shape == A
        NP[0] += 1
        c = -c if f.t + g.t == 2 else c
        p = f.poly(W) * g.poly(W)
        acc = p * c if acc is None else acc + p * c
        r += abs(c) * (f.l1() * g.r + g.l1() * f.r + f.r * g.r)
    z = np.zeros((2 * A[0] - 1) * W[0] * W[1], object)
    q = acc.coeffs()
    z[:len(q)] = q
    z = z.reshape((2 * A[0] - 1,) + W)
    return cut(z, M, den << B, r, t, re)
    # ------------------------------------------------ the family (exact dyadic numbers)
f_ = open(fn, 'rb')
rd = lambda n: [int.from_bytes(f_.read(16), 'little', signed=True) for _ in range(n)]
mons = [[a for a in itertools.product(range(n + 1), repeat=4) if sum(a) == n] for n in range(7)]
ix = [{a: i for i, a in enumerate(M)} for M in mons]
e1 = [ix[1][tuple((int(i == j) for i in range(4)))] for j in range(4)]
FB = []
EX = []
for d in range(4):
    q = rd(4)
    FB.append(tuple(q[:3]))
    v = rd(4 * q[3])
    EX.append([tuple(v[4 * i:4 * i + 4]) for i in range(q[3])])
    assert EX[d] == mons[d] and all((x <= y for x, y in zip(FB[d], BX[d])))
# Theta_d,l, coefficient of each monomial, 2^-B
TH = [[[0] * len(mons[d]) for l in range(4)] for d in range(4)]
for d in range(4):
    for i in range(len(mons[d])):
        for l, x in enumerate(rd(4)):
            TH[d][l][i] = x << 8 + 15 * d
om = [r[0] for r in TH[0]]
mu = rd(2)
m = rd(2)
FAM = []
# Phi_d: list of monomials, 4 components x1,x2,u1,u2; stored as 2^(120-15d) times the coefficient
for d in range(4):
    sh_ = [2 * q + 1 for q in FB[d]]
    n_ = sh_[0] * sh_[1] * sh_[2]
    FAM.append([])
    for i in range(len(mons[d])):
        FAM[d].append([])
        for c in range(4):
            r_ = np.frombuffer(f_.read(16 * n_), np.uint64).reshape(-1, 2)
            nz = np.flatnonzero(r_.any(1))
            o = np.zeros(n_, object)
            o[nz] = [(h << 64) + l << 15 * d for h, l in zip(r_[nz, 1].astype(np.int64).tolist(), r_[nz, 0].tolist())]
            FAM[d][i].append(F(o.reshape(sh_), 0, int(c > 1)))
say('family read, boxes', [f[0][0].M for f in FAM])
# sum_l w_l d_l f, w integers 2^-B; the tail of the derivative is counted exactly
def D(w, f, M):
    K = f.M
    s = 0
    for l in range(3):
        s = s + np.arange(-K[l], K[l] + 1).astype(object).reshape([-1 if q == l else 1 for q in range(3)]) * w[l]
    a = f.a * (s + w[3])
    return cut(-a if f.t else a, M, ONE, 0, 1 - f.t)
unit = lambda l: [ONE if q == l else 0 for q in range(4)]
# v ~ 1/|x|: (|x|^-3, |x|^-2, eta) by Lemma 6
def invr(x):
    M = x.M
    s = sumprod([(1, x, x.conj())], M, 1, True)
    G = [next((q for q in range(3 * k + 8, 9999) if _sm(q))) for k in M]
    a = np.array([float(int(q)) / 2.0 ** B for q in x.a.ravel()]).reshape(x.a.shape)
    h = np.zeros(G)
    ii = np.ix_(*[np.arange(-k, k + 1) % g for k, g in zip(M, G)])
    h[ii] = a
    w = np.fft.ifftn(1 / abs(np.fft.fftn(h))).real[ii]
    w = (w + w[::-1, ::-1, ::-1]) / 2
    # a start value only: noise of double precision near the edge of the box cannot be repaired by the Newton steps (the error leaves the box), so it is removed here
    far = [abs(np.arange(-k, k + 1)) > k - k // 8 for k in M]
    w[abs(w) < 3e-17] = 0
    w[far[0]] = 0
    w[:, far[1]] = 0
    w[:, :, far[2]] = 0
    v = F(np.array([toint(float(q)) for q in w.ravel()], object).reshape(w.shape))
    # Newton in exact arithmetic v <- v(3-v^2 s)/2, then forget the radius: v is a polynomial
    for _ in range(2):
        y = sumprod([(1, v, v)], M, 1, True)
        y = sumprod([(1, y, F(s.a))], M, 1, True)
        y = F(-y.a)
        y.a[M] += 3 * ONE
        v = F(sumprod([(1, v, y)], M, 2, True).a)
    v2 = sumprod([(1, v, v)], M, 1, True)
    h = sumprod([(1, v2, s)], M, 1, True)
    h.a[M] -= ONE
    h.n = None
    eta = h.tot()
    assert eta * 10 < ONE and int(v.a.sum()) > 0, 'Lemma 6 fails: eta=%.2e' % (eta / ONE)
    v3 = sumprod([(1, v2, v)], M, 1, True)
    g = cd(3 * eta, 2) + cd(3 * eta * eta, ONE)
    v3 = F(v3.a, v3.r + cd(v3.tot() * g, ONE))
    g2 = eta + cd(6 * eta * eta, 5 * ONE)
    v2 = F(v2.a, v2.r + cd(v2.tot() * g2, ONE))
    return (v3, v2, eta, v.l1(), s)
def _sm(q):
    for p in (2, 3, 5):
        while q % p == 0:
            q //= p
    return q == 1
def pairs(na, nb):
    return [(i, j, ix[na + nb][tuple((x + y for x, y in zip(p, q)))]) for i, p in enumerate(mons[na]) for j, q in enumerate(mons[nb])]
# degree-n part of x/|x|^3 ; x[d] list of jets, d<=min(n,3)
def force(x, n):
    M = x[0][0].M
    u0, si, eta, vn, s0 = invr(x[0][0])
    s = [[s0]]
    u = [[u0]]
    xc = [[f.conj() for f in q] for q in x]
    for d in range(1, n + 1):
        T = [[] for _ in mons[d]]
        for a in range(d + 1):
            if a >= len(x) or d - a >= len(x):
                continue
            for i, j, k in pairs(a, d - a):
                if (a, i) <= (d - a, j):
                    T[k].append((1 if (a, i) == (d - a, j) else 2, x[a][i], xc[d - a][j]))
        s.append([sumprod(q, M, 1, True) for q in T])
        T = [[] for _ in mons[d]]
        for j in range(1, d + 1):
            for i, l, k in pairs(j, d - j):
                T[k].append((-(3 * j + 2 * (d - j)), s[j][i], u[d - j][l]))
        u.append([sumprod([(1, sumprod(q, M, 2 * d, True), si)], M, 1, True) for q in T])
    T = [[] for _ in mons[n]]
    for a in range(min(n, len(x) - 1) + 1):
        for i, j, k in pairs(a, n - a):
            T[k].append((1, x[a][i], u[n - a][j]))
    return ([sumprod(q, M) for q in T], eta, vn)
def defect(n, M):
    """degree-n part of X(Phi)-sum Theta_l d_l Phi, components x1,x2,u1,u2, for every monomial"""
    G = []
    info = []
    for w in range(3):
        x = []
        for d in range(min(n, 3) + 1):
            x.append([])
            for f in FAM[d]:
                c = [cut(f[q].a, M, 1, 0, 0) for q in (0, 1)]
                x[-1].append(c[w] if w < 2 else c[0] - c[1])
        g, eta, vn = force(x, n)
        G.append(g)
        info.append((eta, vn))
        del x
    out = []
    for k, mo in enumerate(mons[n]):
        e = [None] * 4
        if n < 4:
            U = [cut(FAM[n][k][q].a, M, 1, 0, 1) for q in (2, 3)]
            cm = U[0].scale(mu[0]) + U[1].scale(mu[1])
            e[0], e[1] = (U[0] + cm, U[1] + cm)
        e[2] = F(-G[0][k].a, G[0][k].r) - G[2][k].scale(mu[1])
        e[3] = F(-G[1][k].a, G[1][k].r) + G[2][k].scale(mu[0])
        for j in range(min(n, 3) + 1):
            if n - j > 3:
                continue
            for ib, bb in enumerate(mons[n - j]):
                c = tuple((x - y for x, y in zip(mo, bb)))
                if min(c) < 0:
                    continue
                w = [TH[j][l][ix[j][c]] for l in range(4)]
                for q in range(4):
                    y = D(w, FAM[n - j][ib][q], M)
                    e[q] = F(-y.a, y.r, y.t) if e[q] is None else e[q] - y
        out.append(e)
    return (out, info)
A = lambda v: arb(fmpz(int(v))) / arb(fmpz(ONE))
S = lambda x: float(x.abs_upper()) if isinstance(x, arb) else x / ONE
# sum_j m_j Re(conj(l_xj) w_uj - conj(l_uj) w_xj)
def omega(l, w, M):
    T = []
    for j in (0, 1):
        T += [(m[j], l[j].conj(), w[2 + j]), (-m[j], l[2 + j].conj(), w[j])]
    return sumprod(T, M, ONE, True)
nm = lambda f: [c.tot() for c in f]
R = {}
# C0..C3: norms of the defect components for every monomial
for n in range(4):
    if n < 4:
        e, info = defect(n, BX[n])
        R['E%d' % n] = [nm(f) for f in e]
        mx = [max((q[c] for q in R['E%d' % n])) for c in range(4)]
        say('C%d: |defect of degree %d|_1 by component x1,x2,u1,u2:' % (n, n), ' '.join(('%.3e' % S(q) for q in mx)), '| epsilon of Lemma 6', ' '.join(('%.1e' % S(q[0]) for q in info)), '| products', NP[0])
        # sup 1/|x| <= |v|_1 (1-eta)^(-1/2) <= |v|_1(1+eta)
        if n == 0:
            R['rinv'] = [cd(q[1] * (ONE + q[0]), ONE) for q in info]
        del e
        if ONLY0:
            json.dump({'control': 'degree 0 only', 'E0': R['E0'], 'B': B}, open(OUT, 'w'))
            say('RESULT degree 0 written')
            sys.exit()
        # norms of the frame
M = BX[4]
LL = [[D(unit(l), FAM[0][0][c], M) for c in range(4)] for l in range(4)]
LF = [[D(unit(l), FAM[0][0][c], FAM[0][0][c].M) for c in range(4)] for l in range(4)]
R['L'] = [nm(f) for f in LF]
R['N'] = [nm(FAM[1][e1[j]]) for j in range(4)]
R['dPhi'] = [None] + [[[nm([D(unit(l), f[c], f[c].M) for c in range(4)]) for l in range(4)] for f in FAM[d]] for d in (1, 2, 3)]
R['Phi'] = [None] + [[nm(f) + [(f[0] - f[1]).tot()] for f in FAM[d]] for d in (1, 2, 3)]
# C4: I part of the degree-4 term by products, theta part by norms
e, info = defect(4, M)
R['E4'] = [nm(f) for f in e]
R['C4'] = [[omega(LL[i], f, M).tot() for f in e] for i in range(4)]
say('C4: l1 of the I part of degree 4, largest monomial by row:', ' '.join(('%.3e' % S(max(q)) for q in R['C4'])), '| products', NP[0])
del e
# C6: Pi D(.,0)-1 and the I rows of Pi Phi_2
M = BX[3]
cu = lambda f: [cut(c.a, M, 1, 0, c.t) for c in f]
LL = [[D(unit(l), FAM[0][0][c], M) for c in range(4)] for l in range(4)]
NN = [cu(FAM[1][e1[j]]) for j in range(4)]
LN = []
R['LL'] = [[omega(LL[i], LL[j], M).tot() if j != i else 0 for j in range(4)] for i in range(4)]
R['NN'] = [[omega(NN[i], NN[j], M).tot() if i != j else 0 for j in range(4)] for i in range(4)]
R['LN'] = [[0] * 4 for _ in range(4)]
for i in range(4):
    for j in range(4):
        q = omega(LL[i], NN[j], M)
        if i == j:
            q.a[M] -= ONE
            q.n = None
        R['LN'][i][j] = q.tot()
R['C2'] = [[omega(LL[i], cu(f), M).tot() for f in FAM[2]] for i in range(4)]
say('C6: |L^T J N1-1|, |L^T J L|, |N1^T J N1| at most', *['%.2e' % S(max(map(max, R[q]))) for q in ('LN', 'LL', 'NN')], '| |L^T J Phi_2| %.2e' % S(max(map(max, R['C2']))), '| products', NP[0])
json.dump({'B': B, 'mons': mons[:5], 'm': m, 'mu': mu, 'TH': TH, 'R': R, 'om': om, 'boxes': BX, 'control': 'none'}, open(OUT, 'w'))
say('RESULT norms written')

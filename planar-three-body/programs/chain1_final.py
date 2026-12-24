"""Chain 1, last step: the inequality (H1)-(H4) of Theorem 2 (actions I_1, I_2, I_3 and the scaling s) from the bounds printed by chain1_defects and chain1_scale.
Integers with directed rounding only (2^-400, every operation is rounded up).

usage: python chain1_final.py family.bin LOG0,LOG1,LOG2,LOG3,LOG4 D_km years scale.txt chain1_scale.log [out.json]     (LOGn: output of chain1_defects for degree n)
Variables J = 2^15 I and 2^15 s. The function 'quant' bounds all rows and columns for four actions (it is the one of version 1); it is called with b_4 = 0, and
'change' passes to the rows and columns of Theorem 2. The json file has the format of chain2_defects.py, so that chain2_final.py can repeat the step in ball
arithmetic; its entry 'box' is read by test_points_box.py."""
import sys, json, itertools, math
from fractions import Fraction as Q
P = 400
ONE = 1 << P
up = lambda q: -((-q.numerator << P) // q.denominator)
H = lambda s: up(Q(float.fromhex(s)))
mul = lambda a, b: -(-a * b >> P)
def div(a, b):
    return -((-a << P) // b)
def prod(*v):
    r = ONE
    for x in v:
        r = mul(r, x)
    return r
mon = [[a for a in itertools.product(range(n + 1), repeat=4) if sum(a) == n] for n in range(5)]
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
ex = []
for d in range(4):
    h = rd(4)
    v = rd(4 * h[3])
    ex.append([tuple(v[4 * i:4 * i + 4]) for i in range(h[3])])
TH = [{a: rd(4) for a in ex[d]} for d in range(4)]
mu = rd(2)
m = rd(2)
mf = [up(Q(x, 1 << 120)) for x in m]
muf = [up(Q(x, 1 << 120)) for x in mu]
E = [{} for _ in range(5)]
C4 = [{} for _ in range(4)]
C2 = [{} for _ in range(4)]
LN, LL, NN = [[[0] * 4 for _ in range(4)] for _ in range(3)]
PH = [{} for _ in range(4)]
DP = [{} for _ in range(4)]
RI = None
done = set()
for n, fn in enumerate(sys.argv[2].split(',')):
    for s in open(fn):
        t = s.split()
        if not t:
            continue
        if t[0] == 'E' and int(t[1]) == n:
            E[n][tuple(map(int, t[2:6]))] = [H(x) for x in t[6:10]]
        elif t[0] == 'RINV' and n == 0:
            RI = [H(x) for x in t[1:4]]
        elif t[0] == 'RESULT' and t[1] == 'degree':
            done.add(int(t[2]))
        elif n == 4:
            if t[0] == 'C4' and len(t) == 7 and (t[1] in '0123'):
                C4[int(t[1])][tuple(map(int, t[2:6]))] = H(t[6])
            elif t[0] == 'C2':
                C2[int(t[1])][tuple(map(int, t[2:6]))] = H(t[6])
            elif t[0] in ('LN', 'LL', 'NN'):
                {'LN': LN, 'LL': LL, 'NN': NN}[t[0]][int(t[1])][int(t[2])] = H(t[3])
            elif t[0] == 'PHI':
                PH[int(t[1])][tuple(map(int, t[3:7]))] = [H(x) for x in t[7:12]]
            elif t[0] == 'DPHI':
                DP[int(t[1])].setdefault(tuple(map(int, t[3:7])), {})[int(t[2])] = [H(x) for x in t[7:11]]
assert done == {0, 1, 2, 3, 4} and all((len(E[n]) == len(mon[n]) for n in range(5))) and all((len(C4[i]) == 35 and len(C2[i]) == 10 for i in range(4)))
z = (0, 0, 0, 0)
un = [tuple((int(i == j) for i in range(4))) for j in range(4)]
Lx = [DP[0][z][l] for l in range(4)]
Nx = [PH[1][un[j]] for j in range(4)]
# |sum m_j (conj(a_x) e_u - conj(a_u) e_x)|
pair = lambda A, e: sum((mul(mf[j], mul(A[j], e[2 + j]) + mul(A[2 + j], e[j])) for j in (0, 1)))
S15 = 1 << 15
# theta rows: N_1 = 2^15 (scaled column)
rowT = lambda e: [pair(Nx[i], e) * S15 for i in range(4)]
# J rows = 2^15 L^T J
rowI = lambda e: [pair(Lx[i], e) * S15 for i in range(4)]
root = lambda q, n: (lambda lo: lo)(iroot(q, n))
# floor of n-th root of the integer x
def iroot(x, n):
    lo, hi = (0, 1 << x.bit_length() // n + 1)
    while lo < hi - 1:
        c = (lo + hi) // 2
        if c ** n <= x:
            lo = c
        else:
            hi = c
    return lo
n2 = Q('0.0339588042')
AU = Q('149597870.7')
Dk = Q(sys.argv[3])
YR = Q(sys.argv[4])
PI = Q('3.14159265358979323846264338327950289')
# length unit n2^(-2/3) au
T = up(YR * 2 * PI * n2)
r23 = Q(iroot((n2.numerator ** 2 << 3 * P) // n2.denominator ** 2, 3) + 1, 1 << P)
dl = up(Dk / AU * r23)
ball = [dl, dl, mul(up(Q('2.4825')), dl), dl]
pw = lambda b, a: prod(*[b[i] for i in range(4) for _ in range(a[i])])
def dpw(b, a, j):
    if not a[j]:
        return 0
    c = list(a)
    c[j] -= 1
    return a[j] * pw(b, c)
def quant(b):
    W = {a: pw(b, a) for n in range(5) for a in mon[n]}
    K = [[0] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            K[i][j] += LN[j][i] * S15
            K[4 + i][4 + j] += LN[i][j] * S15
            K[i][4 + j] += NN[i][j] * S15
            K[4 + i][j] += LL[i][j] * S15
        # LN: the bound is for L^T J (2^-15 N1) - 2^-15 ; NN for both columns scaled: theta row (unscaled N1) times scaled column needs one factor 2^15 ; LL: J row has the factor 2^15
    for l in range(4):
        e = [sum((mul(W[a], DP[n][a][l][c]) for n in (1, 2, 3) for a in mon[n])) for c in range(4)]
        x, y = (rowT(e), rowI(e))
        for i in range(4):
            K[i][l] += x[i]
            K[4 + i][l] += y[i]
    for j in range(4):
        e2 = [sum((mul(dpw(b, a, j), PH[n][a][c]) for n in (2, 3) for a in mon[n])) for c in range(4)]
        e3 = [sum((mul(dpw(b, a, j), PH[3][a][c]) for a in mon[3])) for c in range(4)]
        x, y = (rowT(e2), rowI(e3))
        for i in range(4):
            K[i][4 + j] += x[i]
            K[4 + i][4 + j] += y[i] + sum((mul(dpw(b, a, j), C2[i][a]) for a in mon[2])) * S15
    e = [[sum((mul(W[a], E[n][a][c]) for a in mon[n])) for c in range(4)] for n in range(5)]
    t = [None] + [[sum((mul(W[a], up(Q(abs(TH[j][a][l]), 1 << 112))) for a in ex[j])) for l in range(4)] for j in (1, 2, 3)]
    hi = [sum((prod(t[j][l], W[a], DP[n][a][l][c]) for j in (1, 2, 3) for n in (1, 2, 3) if j + n >= 5 for l in range(4) for a in mon[n])) for c in range(4)]
    Y = [[sum((mul(W[a], PH[n][a][c]) for a in mon[n])) for n in (1, 2, 3)] for c in range(5)]
    # weight >=5 part of ri^2 sum_n (n+1) (ri y(s))^n at s=1, summed explicitly to n=30
    def tail(y, ri):
        y = [mul(v, ri) for v in y]
        q = sum(y)
        assert q < ONE // 4
        pol = {0: ONE}
        s = 0
        for n in range(1, 31):
            new = {}
            for w, v in pol.items():
                for k in (1, 2, 3):
                    ww = min(w + k, 5)
                    new[ww] = new.get(ww, 0) + mul(v, y[k - 1])
            pol = new
            s += (n + 1) * pol.get(5, 0)
        s += 32 * prod(*[q] * 31) * 2
        return prod(ri, ri, s)
    g = [tail(Y[0], RI[0]), tail(Y[1], RI[1]), tail(Y[4], RI[2])]
    hi[2] += g[0] + mul(muf[1], g[2])
    hi[3] += g[1] + mul(muf[0], g[2])
    c4 = [sum((mul(W[a], C4[i][a]) for a in mon[4])) * S15 for i in range(4)]
    parts = [rowI(e[n]) for n in range(4)] + [c4, rowI(hi)]
    tot = [sum((e[n][c] for n in range(5))) + hi[c] for c in range(4)]
    return (K, rowT(tot) + [sum((p[i] for p in parts)) for i in range(4)], parts, [sum(y) for y in Y], t)
# e with K e + v <= e, by iteration in floats, then verified
def solve(K, v):
    x = [float(Q(q, ONE)) for q in v]
    k = [[float(Q(q, ONE)) for q in r] for r in K]
    e = x[:]
    for _ in range(4000):
        n = [sum((k[i][j] * e[j] for j in range(8))) + x[i] for i in range(8)]
        if max(n) > 1000000.0:
            return None
        if all((abs(a - c) <= 1e-13 * abs(a) for a, c in zip(n, e))):
            e = n
            break
        e = n
    e = [up(Q(q * (1 + 1e-06) + 1e-100)) for q in e]
    return e if all((sum((mul(K[i][j], e[j]) for j in range(8))) + v[i] < e[i] for i in range(8))) else None
fl = lambda x: float(Q(x, ONE))
# ---- rows L_j - r_j L_4 (j = 1, 2, 3) and rho L_4 ; the column of I_4 is replaced by G Phi, G(x,u) = (x,-u/2)
t0 = [line for line in open(sys.argv[5]) if line[0] != '#'][0].split()
rr = [up(abs(Q(x))) for x in t0[:3]]
rho = up(Q(t0[3]))
LP, QQ = {}, {}
for line in open(sys.argv[6]):
    w = line.split()
    if w and w[0] == 'LP': LP[int(w[1])] = [H(x) for x in w[2:6]]
    if w and w[0] == 'Q': QQ[int(w[1])] = H(w[2])
assert sorted(LP) == sorted(QQ) == [0, 1, 2, 3] and 'RESULT scale chain 1 done' in open(sys.argv[6]).read()
def rows(v):  # bounds for the rows -N_i, L_l -> bounds for the rows of Pi
    return v[:4] + [v[4 + j] + mul(rr[j], v[7]) for j in range(3)] + [mul(rho, v[7])]
def change(K, eta, Y):
    n = [[0] * 8 for _ in range(8)]
    for c in range(7):
        for i, x in enumerate(rows([K[i][c] for i in range(8)])): n[i][c] = x
    half = lambda e: [e[0], e[1], e[2] // 2 + 1, e[3] // 2 + 1]
    GY = half(Y[:4])            # G (Phi - K)
    GF = [x + y for x, y in zip(half(Lx[3]), GY)]       # G Phi ; L_4 = i K has the norms of K
    for i in range(4): n[i][7] = pair(Nx[i], GF)
    for j in range(3): n[4 + j][7] = QQ[j] + pair(LP[j], GY)
    n[7][7] = QQ[3] + mul(rho, pair(Lx[3], GY))
    return n, rows(eta)
sh = lambda v: ' '.join(('%.3e' % fl(x) for x in v))
ell = rowT(ball) + [pair(LP[j], ball) * S15 for j in range(3)] + [mul(rho, rowI(ball)[3])]
b = [mul(x, up(Q('1.01'))) for x in ell[4:]]
ok = None
for it in range(300):
    if max(b) > ONE // 4:
        print('box runs away')
        break
    try:
        K, eta, parts, Y, t = quant(b[:3] + [0])
        K, eta = change(K, eta, Y)
        parts = [rows([0] * 4 + p)[4:] for p in parts]
    except AssertionError:
        print('tail outside the radius')
        break
    sb = -(-b[3] >> 15)                                 # |s| <= sb ; e^(3s/2), e^s <= 1 + 2 sb
    assert sb < ONE // 100
    fac = ONE + 2 * sb
    e, s = (solve(K, [mul(fac, x) for x in eta]), solve(K, [mul(fac, x) for x in ell]))
    if e is None or s is None:
        print('kappa inequality has no solution')
        break
    need = [s[4 + i] + mul(T, e[4 + i]) for i in range(4)]
    if all((need[i] < b[i] for i in range(4))):
        ok = (K, eta, parts, Y, t, e, s, b)
        break
    b = [max(x, mul(y, up(Q('1.02')))) for x, y in zip(b, need)]
if ok:
    K, eta, parts, Y, t, e, s, b = ok
    km = AU / r23 * (1 + Q(1, 10 ** 9))
    print('last action = scaling s; sigma/2^15', sh([-(-x >> 15) for x in s[4:]]), '| box b/2^15', sh([-(-x >> 15) for x in b]))
    print('T e_J by degree 0..4, >=5 relative to the box, by row:', *[' '.join(('%.1e' % (fl(mul(T, p[i])) / fl(b[i])) for i in range(4))) for p in parts], sep='\n   ')
    print('kappa largest entries: (th,th) %.1e (th,J) %.1e (J,th) %.1e (J,J) %.1e' % tuple((fl(max((K[i][j] for i in range(x, x + 4) for j in range(y, y + 4)))) for x, y in ((0, 0), (0, 4), (4, 0), (4, 4)))))
    sb = -(-b[3] >> 15)
    Kn = Lx[3] + [Lx[3][0] + Lx[3][1]]
    Yd = [Y[c] + mul(2 * sb, Y[c] + Kn[c]) for c in range(5)]
    dd = [fl(Yd[c]) * float(km) * 1.000001 for c in range(5)]
    print('displacement km Jupiter %.1f Saturn %.1f mutual %.1f velocity units %.3e %.3e' % (dd[0], dd[1], dd[4], fl(Yd[2]) * 1.000001, fl(Yd[3]) * 1.000001))
if ok:
    # angular velocities and distance to a quasi-periodic function (Proposition 7): with w = e^(-3s0/2) Theta(I0) the differences theta' - w and theta - theta0 - t w.
    # e contains the factor e^(3 b_s/2) already; d/ds of e^(-3s/2) Theta gives 3/2 |Theta|; fac bounds e^(3 b_s/2) and e^(b_s); the last variable is 2^15 s.
    W = {a: pw(b[:3] + [0], a) for n in range(5) for a in mon[n]}
    b0 = b[:3] + [0]
    sup = [up(Q(abs(TH[0][z][l]), 1 << 112)) + sum(t[n][l] for n in (1, 2, 3)) for l in range(4)]
    dT = [[sum((mul(dpw(b0, a, j), up(Q(abs(TH[n][a][l]), 1 << 112))) for n in (1, 2, 3) for a in ex[n])) for j in range(3)] + [-(-3 * sup[l] // S15) // 2 + 1] for l in range(4)]
    print('angular velocities constant up to', sh([e[l] + mul(fac, sum((mul(dT[l][j], mul(T, e[4 + j])) for j in range(4)))) for l in range(4)]), '(unit n2)')
    for y2 in (Q(10 ** 6), Q(8 * 10 ** 6), YR):
        t2 = up(y2 * 2 * PI * n2)
        ph = [mul(t2, e[l]) + mul(fac, mul(mul(t2, t2), sum((mul(dT[l][j], e[4 + j]) for j in range(4))))) // 2 + 1 for l in range(4)]
        ds = [mul(fac, sum((mul(ph[l], DP[0][z][l][c] + sum((mul(W[a], DP[n][a][l][c]) for n in (1, 2, 3) for a in mon[n]))) for l in range(4))) + sum((mul(mul(t2, e[4 + j]), sum((mul(dpw(b0, a, j), PH[n][a][c]) for n in (1, 2, 3) for a in mon[n]))) for j in range(3))) + mul(-(-mul(t2, e[7]) >> 15), Lx[3][c] + Y[c])) for c in (0, 1)]
        print('after %.3g years: angles constant velocity up to' % float(y2), sh(ph), 'rad; distance to the quasi-periodic function at most %.4g km, %.4g km' % tuple((fl(v) * float(km) * 1.000001 for v in ds)))
print('VERDICT', 'PASS' if ok else 'FAIL', 'D %s km, %s years, logs %s' % (sys.argv[3], sys.argv[4], sys.argv[2]))
if ok and len(sys.argv) > 7:
    B = 120
    c = lambda x, n: -(-x << 15 * n >> P - B)
    R = {'E%d' % n: [[c(v, n) for v in E[n][a]] for a in mon[n]] for n in range(5)}
    R['rinv'] = [c(v, 0) for v in RI]
    R['L'] = [[c(v, 0) for v in Lx[l]] for l in range(4)]
    R['N'] = [[c(v, 1) for v in Nx[j][:4]] for j in range(4)]
    R['dPhi'] = [None] + [[[[c(v, n) for v in DP[n][a][l]] for l in range(4)] for a in mon[n]] for n in (1, 2, 3)]
    R['Phi'] = [None] + [[[c(v, n) for v in PH[n][a]] for a in mon[n]] for n in (1, 2, 3)]
    R['C4'] = [[c(C4[i][a], 4) for a in mon[4]] for i in range(4)]
    R['C2'] = [[c(C2[i][a], 2) for a in mon[2]] for i in range(4)]
    R['LL'] = [[c(v, 0) for v in r] for r in LL]
    R['NN'] = [[c(v, 2) for v in r] for r in NN]
    R['LN'] = [[c(v, 1) for v in r] for r in LN]
    th = [[[TH[n][a][l] << 8 + 15 * n for a in mon[n]] for l in range(4)] for n in range(4)]
    fu = lambda x: fl(x) * (1 + 1e-12)
    box = {'b': [fu(x) for x in b], 'kappa': [[fu(x) for x in r] for r in K], 'eta': [fu(x) for x in eta], 'displacement': [fu(x) for x in Yd]}
    json.dump({'B': B, 'mons': mon, 'm': m, 'mu': mu, 'TH': th, 'R': R, 'om': [r[0] for r in th[0]], 'control': 'bounds of chain 1', 'box': box}, open(sys.argv[7], 'w'))

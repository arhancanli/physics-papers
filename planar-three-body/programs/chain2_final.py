"""Chain 2, last step: from the integer norms of chain2_defects.py and chain2_scale.py to (H1)-(H4) of Theorem 2, in ball arithmetic (arb, 400 bits). Every inequality is tested with upper bounds.

usage: python chain2_final.py norms.json D_km years chain2_scale.json [wrong.json | enlarged]     fifth argument: control, the degree-0 defect of a wrong family (or the true one times 10^6) is used
It also reads the json file written by chain1_final.py. The function 'quant' bounds all rows and columns for four actions (it is the one of version 1); it is called with b_4 = 0."""
import sys, json, numpy as np
from flint import arb, fmpz, ctx
ctx.prec = 400
d = json.load(open(sys.argv[1]))
DKM = sys.argv[2] if len(sys.argv) > 2 else '1'
YR = sys.argv[3] if len(sys.argv) > 3 else '5000000000'
ONE = arb(2) ** d['B']
q = lambda v: arb(fmpz(v)) / ONE
up = lambda x: float(arb(x).abs_upper()) * (1 + 1e-14)
R = d['R']
mons = [[tuple(a) for a in M] for M in d['mons']]
TH = d['TH']
m = [q(v) for v in d['m']]
mu = [q(v) for v in d['mu']]
# unit of length: n2^(-2/3) au (GM_sun=1), rounded so that D and T are too large, never too small
n2 = arb('0.0339588042')
LEN = 1 / arb('0.0339588041') ** (arb(2) / 3) * arb('149597870.7')
T = arb(YR) * 2 * arb.pi() * n2
Dl = arb(DKM) * n2 ** (arb(2) / 3) / arb('149597870.7')
nj = [arb('2.4825'), arb(1)]
mat = lambda x: [[q(v) for v in r] for r in x]
mx = lambda v: max((up(x) for x in v))
# |L_i|, |N_j| by component x1,x2,u1,u2
Lx, Nx = (mat(R['L']), mat(R['N']))
def piI(e):
    return [sum((m[j] * (Lx[i][j] * e[2 + j] + Lx[i][2 + j] * e[j]) for j in (0, 1))) for i in range(4)]
def piT(e):
    return [sum((m[j] * (Nx[i][j] * e[2 + j] + Nx[i][2 + j] * e[j]) for j in (0, 1))) for i in range(4)]
def pw(b, a):
    o = arb(1)
    for x, y in zip(b, a):
        o *= x ** y
    return o
def dpw(b, a, j):
    if a[j] == 0:
        return arb(0)
    c = list(a)
    c[j] -= 1
    return a[j] * pw(b, c)
# control: only the defect of degree 0 of a wrong torus is exchanged
CT = json.load(open(sys.argv[5])) if len(sys.argv) > 5 and sys.argv[5] != 'enlarged' else None
if CT:
    assert CT['B'] == d['B']
    R['E0'] = CT['E0']
    d['control'] = CT['control']
if len(sys.argv) > 5 and sys.argv[5] == 'enlarged':
    R['E0'] = [[1000000 * v for v in R['E0'][0]]]
    d['control'] = 'defect x 1e6'
E = [[[q(v) for v in f] for f in R['E%d' % n]] for n in range(5)]
C4 = mat(R['C4'])
C2 = mat(R['C2'])
dP = [None] + [[[[q(v) for v in l] for l in f] for f in R['dPhi'][n]] for n in (1, 2, 3)]
P = [None] + [[[q(v) for v in f] for f in R['Phi'][n]] for n in (1, 2, 3)]
LN, LLm, NN = (mat(R['LN']), mat(R['LL']), mat(R['NN']))
rinv = [q(v) for v in R['rinv']]
z4 = [arb(0)] * 4
# ---- the matrix Pi of Theorem 2: rows <L_j - r_j L_4,.> (j = 1..3), rho <L_4,.> ; columns: angles, I_1..I_3, G Phi with G(x,u) = (x,-u/2)
SC = json.load(open(sys.argv[4]))
assert SC['B'] == d['B']
frac = lambda t: arb(fmpz(int(t.split('/')[0]))) / fmpz(int(t.split('/')[1]))
rj, rho_s = [abs(frac(t)) for t in SC['r']], frac(SC['rho'])
LP, QS = mat(SC['LP']), [q(v) for v in SC['Q']]
TR = np.zeros((8, 8), object)                      # new rows = TR * old rows (nonnegative numbers: bounds go to bounds)
for i in range(8):
    for j in range(8): TR[i, j] = arb(int(i == j and i != 7))
for j in range(3): TR[4 + j, 7] = rj[j]
TR[7, 7] = rho_s
trans = lambda v: [sum((TR[i, j] * v[j] for j in range(8)), arb(0)) for i in range(8)]
with_norms = lambda L, e: sum((m[j] * (L[j] * e[2 + j] + L[2 + j] * e[j]) for j in (0, 1)), arb(0))
def fixed(K, eta, Y):
    cols = [trans([K[i][c] for i in range(8)]) for c in range(7)]
    G = [arb(1), arb(1), arb(1) / 2, arb(1) / 2]
    off = [G[c] * Y[c] for c in range(4)]
    full = [G[c] * (Lx[3][c] + Y[c]) for c in range(4)]
    last = piT(full) + [QS[j] + with_norms(LP[j], off) for j in range(3)] + [QS[3] + rho_s * with_norms(Lx[3], off)]
    cols.append(last)
    return [[cols[c][i] for c in range(8)] for i in range(8)], trans(eta)
def quant(b):
    W = [None] + [[pw(b, a) for a in mons[n]] for n in (1, 2, 3, 4)]
    # kappa: rows and columns theta(0-3), I(4-7)
    K = [[arb(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            K[i][j] += LN[j][i]
            K[i][4 + j] += NN[i][j]
            K[4 + i][j] += LLm[i][j]
            K[4 + i][4 + j] += LN[i][j]
    for l in range(4):
        e = [sum((W[n][a] * dP[n][a][l][c] for n in (1, 2, 3) for a in range(len(mons[n])))) for c in range(4)]
        x, y = (piT(e), piI(e))
        for i in range(4):
            K[i][l] += x[i]
            K[4 + i][l] += y[i]
    for j in range(4):
        e = [sum((dpw(b, mons[n][a], j) * P[n][a][c] for n in (2, 3) for a in range(len(mons[n])))) for c in range(4)]
        e3 = [sum((dpw(b, mons[3][a], j) * P[3][a][c] for a in range(len(mons[3])))) for c in range(4)]
        x, y = (piT(e), piI(e3))
        for i in range(4):
            K[i][4 + j] += x[i]
            K[4 + i][4 + j] += y[i] + sum((dpw(b, mons[2][a], j) * C2[i][a] for a in range(len(mons[2]))))
    part = [E[0][0]] + [[sum((W[n][a] * E[n][a][c] for a in range(len(mons[n])))) for c in range(4)] for n in (1, 2, 3, 4)]
    # degree >= 5: products Theta_j d_l Phi_n and the tail of the force (Lemma 4)
    t = [None] + [[sum((W[j][a] * abs(q(TH[j][l][a])) for a in range(len(mons[j])))) for l in range(4)] for j in (1, 2, 3)]
    hi = [sum((t[j][l] * W[n][a] * dP[n][a][l][c] for j in (1, 2, 3) for n in (1, 2, 3) if j + n >= 5 for l in range(4) for a in range(len(mons[n])))) for c in range(4)]
    Y = [[sum((W[n][a] * P[n][a][c] for a in range(len(mons[n])))) for n in (1, 2, 3)] for c in range(5)]
    # sum_{k>=5} coefficient of s^k in (r-y(s))^-2 = r^-2 (1-Y(s))^-2, Y=y/r
    def tail(y, ri):
        y = [v * ri for v in y]
        h = [arb(1)]
        for k in range(1, 5):
            h.append(sum((y[i - 1] * h[k - i] for i in range(1, min(k, 3) + 1))))
        s = 1 - sum(y)
        assert s > 0
        return ri ** 2 * (1 / s ** 2 - sum((h[i] * h[k - i] for k in range(5) for i in range(k + 1))))
    g = [tail(Y[0], rinv[0]), tail(Y[1], rinv[1]), tail(Y[4], rinv[2])]
    hi[2] += g[0] + mu[1] * g[2]
    hi[3] += g[1] + mu[0] * g[2]
    c4 = [sum((W[4][a] * C4[i][a] for a in range(len(mons[4])))) for i in range(4)]
    cI = [piI(p) for p in part[:4]] + [c4, piI(hi)]
    tot = [sum((p[c] for p in part)) + hi[c] for c in range(4)]
    return (K, piT(tot) + [sum((x[i] for x in cI)) for i in range(4)], cI, [sum(Y[c]) for c in range(5)])
# e with K e+v<e, verified
def solve(K, v):
    F = np.array([[up(x) for x in r] for r in K])
    w = np.array([up(x) for x in v])
    r = max(abs(np.linalg.eigvals(F)))
    if not r < 0.9:
        return (None, r)
    e = [arb(float(x)) for x in np.linalg.solve(np.eye(8) - F, w) * (1 + 1e-06) + 1e-60]
    ok = all((bool(sum((K[i][j] * e[j] for j in range(8))) + v[i] < e[i]) for i in range(8)))
    return (e if ok else None, r)
dx = [Dl, Dl, nj[0] * Dl, nj[1] * Dl]
ell = piT(dx) + [with_norms(LP[j], dx) for j in range(3)] + [rho_s * piI(dx)[3]]
# search of the box: it starts just above the start box and only grows. Every box with need<b is a proof; how it was found does not matter.
# (A start at twice the start box lies above every solution for 3 km, 10 km and 10^11 years.)
b = [arb(1.01 * up(x)) for x in ell[4:]]
res = None
tight = 0
for it in range(2000):
    try:
        K, eta, cI, Y = quant(b[:3] + [arb(0)])
        K, eta = fixed(K, eta, Y)
        cI = [trans(z4 + x)[4:] for x in cI]
    except AssertionError:
        print('tail outside the radius')
        break
    e, rho = solve(K, eta)
    s, _ = solve(K, ell)
    if e is None or s is None:
        print('no solution of the kappa inequality, radius %.2e' % rho)
        break
    grow = (3 * b[3] / 2).exp()                         # the time runs faster by e^(3s/2) at most, the ball grows by e^s at most
    need = [grow * (s[4 + i] + T * e[4 + i]) for i in range(4)]
    if max((up(x) for x in need)) > 0.001:
        print('box runs away')
        break
    if all((bool(need[i] < b[i]) for i in range(4))):
        res = (K, eta, cI, Y, e, s, rho, b)
        if tight:
            break
        # one attempt with the smallest box
        tight = 1
        b = [arb(1.001 * up(x)) for x in need]
        continue
    if tight:
        break
    b = [arb(max(up(x) * 1.001, up(y)) if up(x) >= up(y) else up(y)) for x, y in zip(need, b)]
f = lambda v: ' '.join(('%.2e' % up(x) for x in v))
if res is None:
    print('box at the end', f(b), '| T e_I by degree 0..4, >=5:', *['\n     ' + f([T * y for y in x]) for x in cI])
else:
    K, eta, cI, Y, e, s, rho, b = res
    au = 1 / n2 ** (arb(2) / 3) * (1 + arb('1e-7')) * arb('149597870.7')
    print('start box sigma', f(s[4:]), '| reached box b', f(b), '\nT*eta_I by degree 0..4, >=5:', *['\n     ' + f([T * y for y in x]) for x in cI])
    es = b[3].exp() - 1                                 # displacement with the scaling
    Y = [Y[c] + es * (Lx[3][c] + Y[c]) for c in range(4)] + [Y[4] + es * (Lx[3][0] + Lx[3][1] + Y[4])]
    print('kappa: radius %.2e' % rho, 'max entries th,th %.1e th,I %.1e I,th %.1e I,I %.1e' % tuple((max((up(K[i][j]) for i in range(x, x + 4) for j in range(y, y + 4))) for x, y in ((0, 0), (0, 4), (4, 0), (4, 4)))))
    print('ell', f([x / Dl for x in ell[4:]]), 'ellt', f([x / Dl for x in ell[:4]]))
    print('displacement km: Jupiter %.0f Saturn %.0f mutual %.0f ; velocity (unit n2*length) %.1e %.1e' % tuple([up(Y[0] * au), up(Y[1] * au), up(Y[4] * au), up(Y[2]), up(Y[3])]))
    print('least distances (unit 9.536 au) %.4f %.4f %.4f' % tuple((float((1 / x).lower()) * (1 - 1e-14) for x in rinv)))
r0 = [max((up(x) for x in p)) for p in (piI(E[0][0]),)]
print('largest bounds: C0 %.2e | I part of C1 %.2e, C2 %.2e, C3 %.2e | rows of C4' % (mx(E[0][0]), max((mx(piI(p)) for p in E[1])), max((mx(piI(p)) for p in E[2])), max((mx(piI(p)) for p in E[3]))), f([max(r, key=up) for r in C4]))
print('VERDICT', 'PASS' if res else 'FAIL', 'D %s km, %s years, control %s' % (DKM, YR, d.get('control')))

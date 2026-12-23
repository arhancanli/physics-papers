"""Program A for Proposition 2.1 and Table 1 (code of the paper "Pair order from repulsion away from half filling").   python plaquette_ball.py U_num U_den [wrong-edge|double-alpha]
One square of four sites, hopping 1, repulsion U.  Ball arithmetic (Arb through python-flint).
The two-plaquette space is treated as a space of matrices F[m,n]; K acts as k F + F k'.
Doubles only propose vectors; every statement printed after CERT is proved by residuals and by the inertia of ball matrices."""
import sys, itertools, numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 160
U = arb(int(sys.argv[1])) / int(sys.argv[2]); ctl = sys.argv[3] if len(sys.argv) > 3 else ""
RING = ((0, 1), (1, 2), (2, 3), (3, 0)); CON = ((1, 0), (2, 3)) if ctl != "wrong-edge" else ((1, 0), (2, 1))
def refuse(t): print("REFUSED:", t); sys.exit(1)
occ = lambda n: [sum(1 << i for i in c) for c in itertools.combinations(range(4), n)]
# a state is (up mask, down mask); order of the modes: up 0..3, down 0..3
def basis(nu, nd): return [(a, b) for a in occ(nu) for b in occ(nd)]
def ann(i, s, st):                      # c_{i s} on a basis state
    m = st[s]
    if not m >> i & 1: return None
    sg = bin(m & ((1 << i) - 1)).count("1") + (bin(st[0]).count("1") if s else 0)
    n = list(st); n[s] = m ^ (1 << i); return tuple(n), (-1) ** sg
def cmat(i, s, b0, b1):                 # integer matrix of c_{i s}: span(b0) -> span(b1)
    p = {x: k for k, x in enumerate(b1)}; M = np.zeros((len(b1), len(b0)), int)
    for k, x in enumerate(b0):
        r = ann(i, s, x)
        if r and r[0] in p: M[p[r[0]], k] = r[1]
    return M
def ham(b):
    n = len(b); H = np.zeros((n, n), int)
    for s in (0, 1):
        nb = sorted({r[0] for x in b for i in range(4) for r in [ann(i, s, x)] if r})
        if nb:
            C = [cmat(i, s, b, nb) for i in range(4)]
            for i, j in RING: H -= C[i].T @ C[j] + C[j].T @ C[i]
    return H, np.array([bin(x[0] & x[1]).count("1") for x in b])
sec = {(a, b): basis(a, b) for a in range(5) for b in range(5)}; HH = {k: ham(b) for k, b in sec.items()}; Uf = float(U.mid())
A = lambda M: arb_mat(M.shape[0], M.shape[1], [arb(float(x)) for x in M.reshape(-1)])
def Hball(k, shift=arb(0)):
    h, d = HH[k]; n = len(d); return arb_mat(n, n, [arb(int(h[i, j])) + ((U * int(d[i]) - shift) if i == j else 0) for i in range(n) for j in range(n)])
def negatives(k, t):                    # number of eigenvalues below t
    M = Hball(k, t); n = M.nrows(); a = [[M[i, j] for j in range(n)] for i in range(n)]; c = 0
    for p in range(n):
        d = a[p][p]
        if d < 0: c += 1
        elif not d > 0: raise ArithmeticError("undecided pivot")
        for i in range(p + 1, n):
            f = a[i][p] / d
            for j in range(p + 1, n): a[i][j] = a[i][j] - f * a[p][j]
    return c
norm = lambda M: sum((M[i, j] * M[i, j] for i in range(M.nrows()) for j in range(M.ncols())), arb(0)).abs_upper().sqrt().abs_upper()
def tr(P, Q): return sum((P[i, j] * Q[i, j] for i in range(P.nrows()) for j in range(P.ncols())), arb(0))
spec = {k: np.linalg.eigvalsh(HH[k][0] + Uf * np.diag(HH[k][1])) for k in sec}
def ground(k):
    h, d = HH[k]; ev, v = np.linalg.eigh(h + Uf * np.diag(d)); s = arb(float((ev[0] + 2 * ev[1]) / 3))
    if negatives(k, s) != 1: refuse("ground state of sector %s not simple" % (k,))
    x = A(v[:, :1]); x = x * (1 / tr(x, x).sqrt()); H = Hball(k); e = tr(x, H * x); r = norm(H * x - x * e)
    E = e - arb(0, 1) * 0; low = r * r / (s - e); E = arb((e - low / 2).mid(), (low / 2 + e.rad() + arb(10) ** -40).abs_upper())
    err = (r * 3 / (s - e)).abs_upper(); j = int(np.argmax(abs(v[:, 0]))); sg = 1 if v[j, 0] > 0 else -1
    return arb_mat(len(ev), 1, [sg * x[i, 0] + arb(0, err) for i in range(len(ev))]), E
v4, E4 = ground((2, 2)); v2, E2 = ground((1, 1)); mu = (E4 - E2) / 2; e0 = 2 * E2 - E4; muf, e0f = float(mu.mid()), float(e0.mid())
lev = sorted(((spec[k] - muf * sum(k) - e0f)[j], k) for k in sec for j in range(len(sec[k])))
if lev[0][0] < -1e-7 or sum(l < 1e-7 for l, _ in lev) != 2: refuse("(P1): the lowest charges are not 2 and 4; lowest levels %s" % (lev[:3],))
g = arb(round(lev[2][0] * 0.999 * 2 ** 40)) / 2 ** 40
for k in sec:
    if negatives(k, e0 + mu * sum(k) + g) != (k in ((1, 1), (2, 2))): refuse("(P1) in sector %s" % (k,))
S = lambda x, n=10: x.str(n)
print("CERT U=%s/%s (P1): kernel spanned by |4>,|2>, all 25 sectors, gap g >= %.8f; E(4)=%s E(2)=%s" % (sys.argv[1], sys.argv[2], float(g.mid()), S(E4), S(E2)))
vec, home = {4: v4, 2: v2}, {4: (2, 2), 2: (1, 1)}
def k_ball(k): return Hball(k, e0 + mu * sum(k))
def sylvester(k1, k2, F):               # approximate Y with k1 Y + Y k2 = F, returns Y and the norm of the residual
    n = lambda k: np.linalg.eigh(HH[k][0] + Uf * np.diag(HH[k][1]) - (e0f + muf * sum(k)) * np.eye(len(sec[k])))
    (l1, V1), (l2, V2) = n(k1), n(k2); K1, K2 = k_ball(k1), k_ball(k2); Y = None; R = F
    for _ in range(2):
        f = np.array([[float(R[i, j].mid()) for j in range(R.ncols())] for i in range(R.nrows())])
        y = A(V1 @ ((V1.T @ f @ V2) / (l1[:, None] + l2[None, :])) @ V2.T); Y = y if Y is None else Y + y
        Y = arb_mat(Y.nrows(), Y.ncols(), [Y[i, j].mid() for i in range(Y.nrows()) for j in range(Y.ncols())]); R = F - K1 * Y - Y * K2
    return Y, norm(R)
def channel(a, b, s, gain):             # part of T|a>|b> in which R gains (gain=1) or loses (gain=0) one electron of spin s, up to one common sign
    ka, kb = home[a], home[b]; d = (1, 0) if s == 0 else (0, 1); q = 1 if gain else -1
    k1 = (ka[0] + q * d[0], ka[1] + q * d[1]); k2 = (kb[0] - q * d[0], kb[1] - q * d[1]); F = None
    for i, j in CON:
        c = cmat(i, s, sec[k1], sec[ka]).T if gain else cmat(i, s, sec[ka], sec[k1]); e = cmat(j, s, sec[kb], sec[k2]) if gain else cmat(j, s, sec[k2], sec[kb]).T
        t = (A(c) * vec[a]) * (A(e) * vec[b]).transpose(); F = t if F is None else F + t
    return k1, k2, F
def form(P, Q):                         # <P, K^{-1} Q>
    k1, k2, F = P; assert (k1, k2) == Q[:2]; Yq, rq = sylvester(k1, k2, Q[2]); Yp, rp = (Yq, rq) if P is Q else sylvester(k1, k2, F)
    val = tr(Yp, Q[2]) + tr(F, Yq) - tr(Yp, k_ball(k1) * Yq + Yq * k_ball(k2)); return val + arb(0, (rp * rq / (2 * g)).abs_upper())
def diag(a, b): 
    t = arb(0)
    for s in (0, 1):
        for q in (0, 1): c = channel(a, b, s, q); t -= form(c, c)
    return t
e44, e22, e24, e42 = diag(4, 4), diag(2, 2), diag(2, 4), diag(4, 2)
X = sum((form(channel(2, 4, 1 - s, 1), channel(4, 2, s, 0)) for s in (0, 1)), arb(0))      # signs: -T = +(c d^+) on |4>|2>, -(c^+ d) on |2>|4>
print("CERT e44=%s e22=%s e24=%s e42=%s X=%s" % tuple(map(S, (e44, e22, e24, e42, X))))
if not X < 0: refuse("(P2): X is not negative")
if not (e24 < e44 and e24 < e22 and e42 < e44 and e42 < e22): refuse("(P3)")
D = arb(0)
for i, j, sg in ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1)):
    for p, q in ((i, j), (j, i)):       # c_{q down} c_{p up}
        M = cmat(q, 1, sec[1, 2], sec[1, 1]) @ cmat(p, 0, sec[2, 2], sec[1, 2]); D += sg * tr(v2, A(M) * v4)
if not (D < 0 or D > 0): refuse("(P4)")
u = e24 - e44; V0 = e44 + e22 - 2 * e24; aX = abs(X); r1 = (u * u + 8 * aX * aX).sqrt(); r2 = ((u + V0) ** 2 + 8 * aX * aX).sqrt()
dm = -(abs(u) / r1 + (u + V0) / r2) / 2; de = (1 - dm) / 2; al2 = de / (2 * abs(dm))
pm = ((1 - u / r1) / 2).sqrt(); pe = ((1 + u / r1) / 4).sqrt(); f13 = ((1 + (u + V0) / r2) / 2).sqrt(); f12 = ((1 - (u + V0) / r2) / 4).sqrt()
re, rm = pm * f12 + pe * f13, 2 * pe * f12; c = abs(D) * (2 * re + rm)
def Delta(a2): return V0 * de * (de + 2 * a2 * dm) / (2 * aX * re * (re + 2 * a2 * rm))
conv = ((V0 - u) / 2 + r1 - r2 / 2, u / 2 + V0 + r2 - r1 / 2)
print("CERT |w|=%s alpha_*=%s J'=%s c=%s r_end=%s r_mid=%s delta_mid=%s; second differences %s, %s" % tuple(map(S, (abs(D), al2.sqrt(), aX * re * (re + 2 * al2 * rm), c, re, rm, dm) + conv)))
if ctl == "double-alpha" and not Delta(4 * al2) >= 0: refuse("ratio 2 alpha_*: V' is negative, Delta=%s" % S(Delta(4 * al2)))
# ratio with Delta = 1/10
z = arb(1) / 10; a10 = ((V0 * de * de - z * 2 * aX * re * re) / (2 * aX * re * 2 * rm * z - 2 * V0 * de * dm)).sqrt()
print("CERT Delta(0)=%s Delta(99/100)=%s Delta(1)=%s ratio with Delta=1/10: %s" % (S(Delta(arb(0)), 8), S(Delta((arb(99) / 100) ** 2), 6), S(Delta(arb(1)), 6), S(a10, 8)))
print("CERT 99/100 in window: %s ; 1 in window: %s" % (bool(al2.sqrt() > arb(99) / 100 and a10 < arb(99) / 100), bool(al2 > 1)))
print("RESULT A OK")

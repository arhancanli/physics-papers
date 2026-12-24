"""One square of four sites (hopping 1, repulsion U) and one weak contact between two squares, in ball arithmetic (Arb through python-flint).
usage: plaquette_ball.py U_num U_den [layer]      without "layer": two parallel bonds, corners 1,2 to corners 0,3; "layer": four bonds i to i.
Proves for U = U_num/U_den: the ground states of k = h - mu_0 N - const are one state |4> and one state |2>, the gap g, and encloses the second-order
numbers e44, e22, e24, X, V, v = V/(2|X|), a = (e22-e44)/2 and |w|.  The space of two squares is treated as a space of matrices F[m,n]; K acts as k F + F k'.
Doubles only propose vectors; every line that starts with CERT is proved by residuals and by the inertia of ball matrices."""
import sys, itertools, numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 160
U = arb(int(sys.argv[1])) / int(sys.argv[2]); ctl = sys.argv[3] if len(sys.argv) > 3 else ""
RING = ((0, 1), (1, 2), (2, 3), (3, 0)); CON = ((0, 0), (1, 1), (2, 2), (3, 3)) if ctl == "layer" else ((1, 0), (2, 3))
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
if lev[0][0] < -1e-7 or sum(l < 1e-7 for l, _ in lev) != 2: refuse("(spectrum): the lowest charges are not 2 and 4; lowest levels %s" % (lev[:3],))
g = arb(round(lev[2][0] * 0.999 * 2 ** 40)) / 2 ** 40
for k in sec:
    if negatives(k, e0 + mu * sum(k) + g) != (k in ((1, 1), (2, 2))): refuse("(spectrum) in sector %s" % (k,))
S = lambda x, n=10: x.str(n)
print("CERT U=%s/%s (spectrum): kernel spanned by |4>,|2>, all 25 sectors, gap g >= %.8f; E(4)=%s E(2)=%s" % (sys.argv[1], sys.argv[2], float(g.mid()), S(E4), S(E2)))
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
if not X < 0: refuse("X is not negative")
if not (e24 < e44 and e24 < e22 and e42 < e44 and e42 < e22): refuse("e24 is not below e44 and e22")
D = arb(0)
for i, j, sg in ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1)):
    for p, q in ((i, j), (j, i)):       # c_{q down} c_{p up}
        M = cmat(q, 1, sec[1, 2], sec[1, 1]) @ cmat(p, 0, sec[2, 2], sec[1, 2]); D += sg * tr(v2, A(M) * v4)
if not (D < 0 or D > 0): refuse("w = 0 not excluded")

V0 = e44 + e22 - 2 * e24; v = V0 / (2 * abs(X)); a = (e22 - e44) / 2
print("CERT contact=%s V=%s v=V/2|X|=%s a=%s a/|X|=%s |w|=%s" % ("layer" if ctl == "layer" else "edge", S(V0), S(v), S(a), S(a / abs(X), 6), S(abs(D))))
nb = arb(1) / 2 - a / (2 * (1 + v) * abs(X)); print("CERT nb at c=0: %s, electrons per site of a square 1-nb/2: %s" % (S(nb, 6), S(1 - nb / 2, 6)))
if not (V0 > 0 and nb > 0 and nb < 1): refuse("V > 0 or 0 < nb < 1")
print("RESULT ok U=%s/%s %s" % (sys.argv[1], sys.argv[2], ctl))

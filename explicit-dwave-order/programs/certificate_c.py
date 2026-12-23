#!/usr/bin/env python3
"""Program C: the whole chain of Sections 5 to 9 in ball arithmetic, started from the certified enclosures of one plaquette (unit_enclosures.py).
No floating-point number enters except as a free parameter (theta, alpha, h_0, m, multipliers of the linear programmes, trial vectors).
usage: certificate_c.py [--case 1/LAM TFAC V1 V2] [--small]      written from the text of the paper; no code of programs A, B"""
import sys, os, itertools, time
from math import comb
import numpy as np
from scipy.optimize import linprog
from flint import arb, fmpq, fmpq_mat, ctx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import unit_enclosures as un
from unit_enclosures import lo, up, lmax_up
ctx.prec = 160; t0 = time.time(); F = lambda a, b=1: arb(fmpq(a, b)); mid = lambda x: float(x.mid())
N = un.build()
Gam, Gae = [arb(x) for x in ("0.70249", "0.33066")]; assert N["Gamma"] > Gam and N["Gamma_e"] > Gae
J, De, c0, eJ, gJ, kh, r0, cD = [N[x] for x in ("J", "Delta", "c0/J", "e/J", "g/J", "khat", "r0", "c_D")]; gp = up(gJ); assert lo(eJ) > 0 and gp > 0
cP, tP, tM, tC, GP = [up(N[x]) for x in ("c_P", "t_P", "t_M", "t_C", "GPhiP")]; ell = N["ell"]
Ib, IA, Ic, Id = [N["int " + x] for x in ("rho*beta1", "rho*int_alpha", "rho*alpha*(ell-s)/2", "rho*alpha")]
sl = N["slope"]                                               # derivative of (t_p^2+V^2)^(1/2) on the window; D = slope * (V_c-V)
print("unit done %.0f s: J=%s Delta=%s khat=%s" % (time.time() - t0, J.str(6), De.str(6), kh.str(6)), flush=True)
# ---- averages over q: E gamma^(2m) = closed walks of length 2m on Z^3 / 6^(2m); Watson's integral for the tail
g_ = lambda p: F(p, 24).gamma(); W = arb(6).sqrt() / (32 * arb.pi() ** 3) * g_(1) * g_(5) * g_(7) * g_(11)
NM = 500; mo = [F(comb(2 * m, m) * sum(comb(m, j) ** 2 * comb(2 * j, j) for j in range(m + 1)), 36 ** m) for m in range(NM + 6)]
v = [F(3, 16), F(1, 2), F(3, 8), F(0), F(-1, 16)]; ev = lambda k: mo[k // 2] if k % 2 == 0 else arb(0)
def half(sh):                                                 # E[ v gamma^sh (1-gamma)^(-1/2) ], upper bound
    s, c = arb(0), arb(1)
    for k in range(2 * NM): s += c * sum((x * ev(k + j + sh) for j, x in enumerate(v)), arb(0)); c = c * (2 * k + 1) / (2 * k + 2)
    return up(s + c * F(9, 8) * (W - sum(mo[:NM], arb(0))))
H0, H1 = half(0), half(1)
Ev = W - (13 - F(1, 6)) / 16                                    # (1-v)/(1-g) = (13+5g-g^2-g^3)/16, mean (13-1/6)/16
assert (13 * 1 - 13 == 0) and all(abs((1 - (3 + 8 * x + 6 * x * x - x ** 4) / 16) - (1 - x) * (13 + 5 * x - x * x - x ** 3) / 16) < 1e-12 for x in (.1, .5, -.7))
# ---- m(d',xi) = max_M [mu_M(d') + xi M^2]; mu_M: largest eigenvalue of -d' sum (S3)^2 - 12 (4-j) on k<=4 spins 1 with S3 = M
def sectors():
    out = []
    for k in range(5):
        for M in range(k + 1):
            st = [c for c in itertools.product((-1, 0, 1), repeat=k) if sum(c) == M]; ix = {c: i for i, c in enumerate(st)}; m = len(st); C = fmpq_mat(m, m); I = fmpq_mat(m, m)
            for c, i in ix.items():
                I[i, i] = 1; C[i, i] += M * M + 2 * k - sum(x * x for x in c)                     # J^2 = (S3)^2 + sum over x,y of (S1S1+S2S2)
                for p in range(k):
                    for q in range(k):
                        if p != q and c[p] < 1 and c[q] > -1: d = list(c); d[p] += 1; d[q] -= 1; C[ix[tuple(d)], i] += 2
            w, one = fmpq_mat(m, m), fmpq_mat(m, m)
            for j in range(k + 1):
                P = I
                for i in range(k + 1):
                    if i != j: P = P * (C - I * (i * (i + 1))) * fmpq(1, j * (j + 1) - i * (i + 1))
                w += P * (4 - j); one += P; assert P * P == P
            assert one == I; out.append((M, w, [sum(x * x for x in c) for c in st]))
    return out
SEC = sectors()
def mu(dp):                                                   # dp rational
    r = {}
    for M, w, q in SEC:
        t = lmax_up_neg([[arb(-12 * w[i, j] - (dp * q[i] if i == j else 0)) for j in range(len(q))] for i in range(len(q))])
        r[M] = max([r.get(M, t), t], key=mid)
    return r
def lmax_up_neg(M):                                           # lmax_up assumes a nonnegative matrix; shift by 100
    return lmax_up([[x + (100 if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(M)]) - 100
DP = [fmpq(i, 2) for i in range(0, 41)]; XI = [fmpq(i, 4) for i in range(-4, 25)]
TAB = {d: mu(d) for d in DP}
CON = [((1, 1, 0, 0), F(50, 3)), ((1, -1, 0, 0), F(16)), ((1, 0, 1, 0), F(20)), ((0, 1, -1, 0), F(0)), ((0, -1, -1, 0), F(0)), ((0, 0, 1, -4), F(0)), ((0, 0, 0, 1), F(4))]
CON += [((3, 3, float(x), -float(d)), F(50) + max((TAB[d][M] + arb(x) * M * M for M in range(5)), key=lambda z: float(up(z)))) for d in DP for x in XI]
def lp(ob, extra=()):                                         # upper bound of ob.(P,r3,z2,Q); |P|<=20, |r3|<=16, 0<=z2<=16, 0<=Q<=4
    con = CON + list(extra); A = np.array([[mid(arb(x)) for x in c] for c, _ in con]); r = linprog([-mid(arb(x)) for x in ob], A, [mid(b) for _, b in con], bounds=[(-20, 20), (-16, 16), (0, 16), (0, 4)], method="highs"); assert r.status == 0
    y = [(arb(-float(x)), con[i]) for i, x in enumerate(r.ineqlin.marginals) if x < 0]; val = sum((a * b for a, (_, b) in y), arb(0))
    for i, B in enumerate((20, 16, 16, 4)):
        z = arb(ob[i]) - sum((a * arb(c[i]) for a, (c, _) in y), arb(0)); val += B * (up(abs(z)) if i < 2 else (up(z) if up(z) > 0 else arb(0)))
    return up(val)
# ---- the matrices of Section 7 (rational; mirrored form)
pr = list(itertools.product((-1, 0, 1), repeat=2)); st = lambda a, b: fmpq(1) if abs(a - b) == 1 else fmpq(0)          # sqrt2 S1
M9 = lambda f: fmpq_mat(9, 9, [f(x, y) for x in pr for y in pr])
S11 = M9(lambda x, y: st(x[0], y[0]) * st(x[1], y[1]) / 2); S1a = M9(lambda x, y: (sum(st(x[0], t) * st(t, y[0]) for t in (-1, 0, 1)) / 2 if x[1] == y[1] else fmpq(0))); S1b = M9(lambda x, y: (sum(st(x[1], t) * st(t, y[1]) for t in (-1, 0, 1)) / 2 if x[0] == y[0] else fmpq(0)))
XY = M9(lambda x, y: fmpq(1) if y[0] - x[0] == y[1] - x[1] and abs(y[0] - x[0]) == 1 else fmpq(0))                     # S1S1'-S2S2' = (S+S+' + S-S-')/2
Zp, Zm = S1a + S1b + 2 * S11, S1a + S1b - 2 * S11
ht = [[(arb(1) if XY[i, j] == 1 else arb(0)) + ((De * x[0] * x[1] + c0 + eJ * (x[0] ** 2 + x[1] ** 2) + gJ * x[0] ** 2 * x[1] ** 2) if i == j else 0) for j in range(9)] for i, x in enumerate(pr)]
def sand(A, B): return [[sum((arb(A[i, k] * B[l, j]) * ht[k][l] for k in range(9) for l in range(9) if A[i, k] * B[l, j] != 0), arb(0)) if pr[i][0] - pr[i][1] == pr[j][0] - pr[j][1] else arb(0) for j in range(9)] for i in range(9)]
XM = [sand(Zp, Zp), sand(Zm, Zm), [[a + b for a, b in zip(r, s)] for r, s in zip(sand(Zp, Zm), sand(Zm, Zp))]]
A0 = [{m: up(max((lmax_up_neg([[x - arb(XY[i, j]) * F(m, 8) for j, x in enumerate(r)] for i, r in enumerate(X)]), arb(0)), key=mid)) for m in range(-160, 161, 4)} for X in XM]
def xs(Pl, Pu): return [min((a + F(m, 8) * (Pu if m > 0 else Pl) for m, a in t.items()), key=mid) for t in A0]
print("tables done %.0f s" % (time.time() - t0), flush=True)
E2 = {}; TH = [fmpq(i, 100) for i in (45, 50, 55, 60, 65, 70, 75, 80, 85)]
SMALL = [False]
NOPE = dict(F=arb(-99), a=arb(-99), rho=arb(0), A=arb(0), ov=arb(0), ea=arb(0), other=arb(0), C0=arb(0), r=arb(0), E=[], rat={})
def chain(lam, tf, v1, v2):                       # one coupling lam (rational), T <= tf lam^2, v1 <= (V_c-V)/lam^2 <= v2
    lam = arb(lam); assert lam * lam * v2 < arb("8.5e-6"); hot = tf > 0; T = arb(tf) * lam ** 2; Jp = J * lam ** 2; eta = lam * arb(24).sqrt(); Go, Ge = Gam - 231 * T, Gae - 231 * T; kap = F(1, 1000) if hot else arb(0)
    dl, dh = lo((lo(sl) * arb(v1)) / J - 24 * eJ), up((up(sl) * arb(v2)) / J - 24 * eJ); D = up(Jp * (24 * eJ + dh)); d = (mid(dl) + mid(dh)) / 2
    s2 = arb(round(.5 - d / 96, 4)); e1 = lo(48 * (4 * s2 * (1 - s2) + c0 + gJ * s2 * s2) - 4 * dh * s2); per = 1 + c0 + 2 * eJ + gp; ep = 48 * per; zeta = up(576 * lam ** 2 * J * per / Gam)
    if (v1, v2) not in E2: E2[v1, v2] = [(arb(t), up(lp([3 / arb(t), 3 * De / arb(t), 0, (12 * gp + 24 * (1 - arb(t)) * eJ) / arb(t) - dl]) + 48 * c0 / arb(t))) for t in TH]
    sT = up(T / Jp * 4 * (3 + 512 * (-kap * Gae / T).exp()).log()) if hot else arb(0)
    def words(q):
        g = up(4 * eta * q / Ge); q0 = up(4 * eta * q / Go); q2 = up((tP * lam + 4 * arb(2).sqrt() * lam * g + 8 * eta * q) / (2 * Go)); qG0 = up(4 * eta * (g + q0) / (Go + Ge)); qG = up((4 * lam * q + 4 * eta * (g + q2)) / (Go + Ge))
        q3 = up((2 * tP * lam * q + 8 * arb(2).sqrt() * lam * qG + 4 * eta * (2 * q2 + q0)) / (3 * Go)); d1 = up(24 * (tM * lam * q + 4 * lam * qG + 4 * eta * q2) / Go)
        assert qG0 <= qG and (SMALL[0] or not hot or min(mid(x) for x in (q, g, q0, q2, qG, qG0, q3, d1)) > 1e-9)       # needed for the second alternative of (5.2), end points with T>0 only
        E = (48 * 92 * tP * lam * q3 * q / Jp, 96 * (tM * lam * q * (d1 + (23 * (q0 ** 2 + qG0 ** 2)).sqrt()) + 8 * lam * q * qG) / Jp, 48 * 8 * arb(2).sqrt() * lam * q2 * g / Jp)
        return g, q0, [up(x) for x in E], dict(g_over_q=g / q, q0_over_q=q0 / q, q2_over_q=q2 / q, qG_over_g=qG / g, q3_over_q=q3 / q, d1_over_q=d1 / q)
    q = up(4 * eta / Go); K = None
    for it in range(60):
        g, q0, E, rat = words(q); K = min((up((b - e1 + zeta * ep + sum(E) + sT) / (1 - t - kap)) for t, b in E2[v1, v2]), key=mid); qn = up((K * Jp / (4 * Gam)).sqrt())
        if mid(qn) > mid(q) * (1 - 1e-8): break
        q = qn
    g, q0, E, rat = words(q); Et = up(sum(E)); p, pg = q * q, g * g
    rhs = lo(e1 - zeta * ep - Et - sT - kap * K - 48 * c0); ex = [((-3, -3 * De, 0, dl - 12 * gp), -rhs)]
    Pl = -lp([-1, 0, 0, 0], ex); Ql = -lp([0, 0, 0, -1], ex); Ql = Ql if Ql > 0 else arb(0); rb = lo(Pl / 2); Pu = F(49, 3)
    if not Pl > 0: return dict(NOPE, K=K, q=q, d=(dl, dh))                  # the linear programme gives nothing
    xp, xm, xx = xs(Pl / 16, Pu / 16); X0, X1 = 24 * (xp + xm + xx), 24 * (xp - xm - xx); assert min(mid(xp), mid(xm)) >= 0 and lo(xx) >= 0
    h0 = arb(mid(((X0 + F(4, 5) * X1) / K).sqrt())); C0 = up(h0 * K + X0 / h0 + 4 * Et + 2 * (dh + 24 * eJ) * (4 - F(3, 2) * Ql)); C1 = X1 / h0; r = C1 / C0; assert r > 0 and r < 1
    js = lam ** 2 * kh; Tp = T / (1 - 2 * ell * T); a = (1 + r * F(3, 5)).sqrt(); mean = a * H0 + r / (2 * a) * (H1 - F(3, 5) * H0)
    if not (1 - r * F(3, 5) / (2 * a * a) > 0): raise ValueError
    A = up((J * C0 / (6 * kh)).sqrt() * mean / 2 + Tp / (6 * js) * Ev); c = 2 if hot else 1; sO = arb("4.0004") if hot else arb(10).sqrt(); assert (arb(8) ** (ell * T)) < arb("1.0001")
    abar = 2 * ell * lam ** 2 * (32 * r0) ** 2; ea = up(abar * (F(9, 8) * (3 * Tp + 2 * (Tp ** 2 + 6 * js * Jp * C0).sqrt()) / (8 * js * kh) + Tp / (2 * js * kh)))
    cT = 2 * cP * eta * (1 + 4 * p).sqrt() + 4 * cP * eta * q + 4 * D
    part = (4 * sO * r0 * (16 * (p + pg) + 12 * (tC * p + 16 * q * g + 4 * pg)).sqrt(), 16 * sO * (eta * Ib + cP * q * eta * IA + D * IA), (16 if hot else 8 * (1 + 4 * p).sqrt()) * cT * Ic, 96 * (q0 + p) * Id, 32 * g * Id)
    eb = up(sum(part) / (arb(2).sqrt() * kh)); Fv = lo(rb - A - c * F(9, 8) * eb - ea); m1 = lo(arb(2).sqrt() * kh * Fv / (16 * c * r0 * (arb("1.0001") if hot else 1)))
    am = lo(arb(2).sqrt() * lo(cD) * m1 - 4 * (4 * (q0 + g) + GP * g)); other = up((8 * (q0 + 2 * g)) ** 2)
    return dict(F=Fv, a=am, rho=rb, A=A, ov=c * F(9, 8) * eb, ea=ea, K=K, q=q, other=other, E=E, d=(dl, dh), C0=C0, r=r, rat=rat)
def cells(v1, v2):
    x, out = float(v1), []
    while x < v2 - 1e-12: y = min(v2, round(x + (.125 if x < v1 + 1 else .25 if x < v1 + 4 else .5), 6)); out.append((fmpq(round(x * 1000), 1000), fmpq(round(y * 1000), 1000))); x = y
    return out
def run(inv, tf, v1, v2, want=None):
    if not arb(v2) / inv ** 2 < arb("8.5e-6"): print("REFUSED: V_c-V leaves the window [0, 8.5e-6] of the enclosures"); return False
    R = [(c, chain(fmpq(1, inv), tf, *c)) for c in cells(v1, v2)]; c, w = min(R, key=lambda z: mid(z[1]["F"])); a = min((x["a"] for _, x in R), key=mid); o = max((x["other"] for _, x in R), key=mid); d = (R[0][1]["d"][0], R[-1][1]["d"][1])
    ok = w["F"] > 0 and (want is None or a > want); f = lambda x: x.str(5, radius=False)
    print("1/%d T<=%s v in [%s,%s] d in [%s,%s] %d cells: min F=%s (cell v=%s..%s) F(last cell)=%s min a=%s other<=%s %s" % (inv, tf, v1, v2, f(d[0]), f(d[1]), len(R), f(w["F"]), c[0], c[1], f(R[-1][1]["F"]), f(a), f(o), "PROVED a>%s" % want.str(3, radius=False) if ok and want else "F>0" if ok else "NOT PROVED"))
    print("     there: rho_b=%s A=%s overlap=%s e_a=%s K=%s q/lam=%s C0=%s r=%s E=%s  largest bound/trivial bound %.3f  t=%.0f s" % (*[f(w[k]) for k in ("rho", "A", "ov", "ea", "K")], f(w["q"] * inv), f(w["C0"]), f(w["r"]), [f(x) for x in w["E"]], max(mid(x) for _, z in R for k, x in [("", arb(0)), *z["rat"].items()] if k != "q2_over_q" and k != "g_over_q"), time.time() - t0), flush=True)
    return ok
if __name__ == "__main__":
    if "--case" in sys.argv:
        i = sys.argv.index("--case"); ok = run(int(sys.argv[i + 1]), fmpq(*[int(x) for x in (sys.argv[i + 2] + "/1").split("/")[:2]]), int(sys.argv[i + 3]), int(sys.argv[i + 4]))
    elif "--small" in sys.argv: SMALL[0] = True; ok = all([run(i, tf, 9, 18) for i, tf in ((3000, 0), (30000, 0), (3000000, 0), (20000, fmpq(1, 4)), (2000000, fmpq(1, 4)), (3000, fmpq(1, 100)), (2000, fmpq(1, 10 ** 6)))])
    else:
        want = [(1500, 0, "0.30"), (2000, 0, "0.49"), (4000, 0, "0.66"), (2000, fmpq(1, 4), "0.06"), (2500, fmpq(1, 4), "0.13"), (4000, fmpq(1, 4), "0.21"), (3000, fmpq(1, 2), "0.08")]
        ok = all([run(i, tf, 9, 18, arb(a)) for i, tf, a in want])
    print("RESULT program C: %s" % ("all cases proved in ball arithmetic" if ok else "NOT proved")); sys.exit(0 if ok else 2)

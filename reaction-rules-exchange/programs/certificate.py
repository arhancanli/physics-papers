"""Theorem 3 (computer-assisted). For four reactions, S = 0 and 1, bond 1.40 and 1.80 A: E_a(s,lam) < E_f(s,lam) for ALL s in [.1,.9], lam in [0,1], and max E_a < max E_f over the path.
Lower bound of E_f at a corner: A = H_f - (e - DEL) rounded to multiples of 2^-54, L = rounded Cholesky factor (multiples of 2^-27), R = A - L L^T computed EXACTLY in 64-bit integers;
then E_f >= e - DEL - (largest row sum of |R|) - ROUND, whatever LAPACK did. Upper bound of E_a: energy of one trial vector of total spin S. Between the corners: Lemma 4.1.
usage: certificate.py   (about two minutes)"""
import time
import numpy as np
from ring import *
DEL, ROUND = 2e-5, 1e-7; P27, P54 = 2.**27, 2.**54
def exact_lower(F, e, damage=0.):
    A = F - (e - DEL) * np.eye(len(F))
    try: L = np.tril(np.linalg.cholesky(A))
    except np.linalg.LinAlgError: return -np.inf
    L[-1, 0] += damage; assert np.abs(A).max() < 200 and (L * L).sum(1).max() < 200        # so that A 2^54 and L L^T 2^54 stay below 2^63
    Ai, Li = np.rint(A * P54).astype(np.int64), np.rint(L * P27).astype(np.int64); R = np.abs((Ai - Li @ Li.T) / P54).sum(1).max() * 1.000001; exact_lower.res = max(exact_lower.res, R); return e - DEL - R - ROUND
exact_lower.res = 0.
class Case:
    def __init__(o, name, S, r, fac=1., swap=1):
        o.ring = R = Ring(len(REACTIONS[name][0]), len(REACTIONS[name][0]) // 2, S); B = R.even() if S == 0 else sp.identity(R.dim).tocsr(); cut = lambda A: (B.T @ A @ B).toarray()
        o.p, o.q = np.array(REACTIONS[name]) * T0; o.kap = np.where(o.p == 0, KCL, KPI) * fac; o.a = R.allowed * swap; o.V = cut(sp.diags(ppp(R, r))).diagonal()
        o.h = [cut(a[0] + (1 + XX) * a[1] + (1 + 2 * XX) * a[2]) for a in R.h]; o.k = [cut(P - sp.diags(e)) for P, e in zip(R.P, R.pairs)]; sg = R.splus(); o.sp = None if sg is None else (sg @ B).toarray(); o.c = {}; o.dim = len(o.V)
        # signs: with the allowed sign all hops are -t; the closing bond changes sign in the forbidden ring
        o.sign = lambda eta: np.array([1.] * (R.n - 1) + [1. if eta == R.allowed else -1.])
    def t(o, s): return (1 - s) * o.p + s * o.q
    def H(o, s, l, eta):
        t, e = o.t(s), o.sign(eta); return np.diag(o.V) - sum(x * y * h for x, y, h in zip(t, e, o.h)) + sum(l * a * x * x * k for a, x, k in zip(o.kap, t, o.k))
    def corner(o, s, l):
        "lower bound of E_f at (s,l); energy of the trial vector x as a function: x.V x, x.h_j x, x.k_j x"
        if (s, l) not in o.c:
            x = np.linalg.eigh(o.H(s, l, o.a))[1][:, 0]; x /= np.linalg.norm(x)
            if o.sp is not None and np.abs(o.sp @ x).max() > 1e-8: raise ArithmeticError("trial vector has another spin")
            F = o.H(s, l, -o.a); e = np.linalg.eigvalsh(F)[0]; o.c[s, l] = (exact_lower(F, e), o.V @ (x * x), np.array([x @ h @ x for h in o.h]) * o.sign(o.a), np.array([x @ k @ x for k in o.k]))
        return o.c[s, l]
    def up(o, v, s, l): t = o.t(s); return v[1] - t @ v[2] + l * (o.kap * t * t) @ v[3] + ROUND
    def err(o, ds, dl): D, m = abs(o.q - o.p), np.maximum(o.p, o.q); return 2 * (o.kap * (D * D * ds * ds + 2 * m * D * ds * dl)).sum()
def run(name, S, r, fac=1., swap=1, cap=12000):
    o = Case(name, S, r, fac, swap); t0 = time.time(); cells, small = 0, 9e9
    todo = [(.1 + .1 * i, .1 + .1 * (i + 1), l / 4, (l + 1) / 4) for i in range(8) for l in range(4)]
    try:
        while todo:
            a, b, l0, l1 = todo.pop(); e = o.err(b - a, l1 - l0); m = 9e9
            for tri in (((a, l0), (b, l0), (a, l1)), ((b, l1), (b, l0), (a, l1))):
                m = min(m, max(min(o.corner(*w)[0] - o.up(o.corner(*v), *w) for w in tri) for v in tri) - 2 * e)
                if m <= 0: break
            if m > 0: cells += 1; small = min(small, m); continue
            if len(o.c) > cap or b - a < 1e-6: return None, "no proof with %d corners" % len(o.c)
            if 3 * (b - a) > l1 - l0: h = (a + b) / 2; todo += [(a, h, l0, l1), (h, b, l0, l1)]
            else: h = (l0 + l1) / 2; todo += [(a, b, l0, h), (a, b, h, l1)]
        bar = 9e9; G = lambda u, v: np.linspace(u, v, 9)
        for l0, l1 in ((i / 4, (i + 1) / 4) for i in range(4)):
            top = max(min(o.corner(s, l0)[0], o.corner(s, l1)[0]) for s in G(.3, .7)); hi = -9e9
            for u in (0., .9):
                e = G(u, u + .1)
                for x, y in zip(e[:-1], e[1:]): v = o.corner(x, l0); hi = max(hi, max(o.up(v, s, l) for s in (x, y) for l in (l0, l1)) + o.err(y - x, l1 - l0))
            bar = min(bar, top - hi)
    except ArithmeticError as x: return None, str(x)
    return bar if bar > 0 else None, "dim %3d cells %4d corners %4d smallest margin %.1e eV, barrier margin %.4f eV, %.0f s, peak %.0f MB" % (o.dim, cells, len(o.c), small, bar, time.time() - t0, peak())
if __name__ == "__main__":
    ok = 0
    for name in ("butadiene", "ethenes", "hexatriene", "dielsalder"):
        for S in (0, 1):
            for r in (1.40, 1.80): b, msg = run(name, S, r); ok += b is not None; print("%-10s S=%d r=%.2f %s | %s" % (name, S, r, "PROVED" if b is not None else "FAIL", msg), flush=True)
    print("largest exact residual %.1e eV; proved %d of 16" % (exact_lower.res, ok))
    for text, a in (("exchange integrals times 4, ethenes S=1", ("ethenes", 1, 1.40, 4.)), ("exchange integrals times 12, butadiene S=1", ("butadiene", 1, 1.40, 12.)), ("rings interchanged, butadiene S=0", ("butadiene", 0, 1.40, 1., -1)), ("rings interchanged, ethenes S=1", ("ethenes", 1, 1.80, 1., -1))):
        b, msg = run(*a, cap=400); print("CONTROL %s (%s): %s" % (text, msg, "refused" if b is None else "ACCEPTED"), flush=True)
    o = Case("hexatriene", 0, 1.40); F = o.H(.5, .5, -o.a); e = np.linalg.eigvalsh(F)[0]; good, bad = exact_lower(F, e), exact_lower(F, e, 1e-2); print("lower bound with the factor %.6f, with one entry of the factor changed by 0.01: %.6f, eigenvalue %.6f" % (good, bad, e))
    print("CONTROL damaged Cholesky factor gives the same bound:", "refused" if bad < good - 1e-3 else "ACCEPTED"); above = exact_lower(F, e + 1e-3); print("CONTROL lower bound above the eigenvalue:", "refused" if above == -np.inf else "ACCEPTED")
    print("RESULT ok" if ok == 16 else "RESULT FAIL")

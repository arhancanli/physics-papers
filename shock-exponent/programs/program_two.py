"""Test program 2 (floating point, written separately, other methods).
(A) isotropic scattering: exit densities from the invariance equations of radiative transfer (H functions), no modes;
(B) any rotation-invariant law: the density at the shock is orthogonal to all forbidden modes (Legendre expansion, determinant);
(C) time scale from the invariance equations with absorption;
(D) exact rational test of the third-order term of G for random laws; numerical size of G on the circle |eps| = 1/10."""
import cmath, random
from fractions import Fraction as Q
import numpy as np

def panels(L, npan=26, n=10, q=.35):
    x, w = np.polynomial.legendre.leggauss(n); e = np.concatenate([[0], L * q ** np.arange(npan, -1, -1)]); X, W = [], []
    for a, b in zip(e[:-1], e[1:]):
        k = 3 if b > .2 * L else 1
        for j in range(k): c = a + (b - a) * j / k; d = a + (b - a) * (j + 1) / k; X.append((c + d) / 2 + (d - c) / 2 * x); W.append((d - c) / 2 * w)
    return np.concatenate(X), np.concatenate(W)

def half_space(v, nu=1., lam=0.):
    """(v+m) f_x = <f> - f - lam Gamma (1+v m)/nu f. Incoming a = v+m in (0,1+v), outgoing b = -(v+m) in (0,1-v). Newton from 0 for H."""
    a, wa = panels(1 + v); b, wb = panels(1 - v); G = 1 / np.sqrt(1 - v * v)
    ca = lambda a: nu / (nu + lam * G * (1 + v * (a - v))); cb = lambda b: nu / (nu + lam * G * (1 + v * (-v - b)))
    A, B = a * ca(a), b * cb(b); P = .5 * A[:, None] / (A[:, None] + B[None, :]) * (cb(b) * wb)[None, :]; S = .5 * B[:, None] / (A[None, :] + B[:, None]) * (ca(a) * wa)[None, :]
    na = len(a); Hp = np.zeros(na); Hm = np.zeros(len(b))
    for _ in range(80):
        F = np.concatenate([Hp - 1 - Hp * (P @ Hm), Hm - 1 - Hm * (S @ Hp)])
        J = np.block([[np.diag(1 - P @ Hm), -Hp[:, None] * P], [-Hm[:, None] * S, np.diag(1 - S @ Hp)]]); d = np.linalg.solve(J, -F); Hp += d[:na]; Hm += d[na:]
        if abs(d).max() < 1e-13 * abs(Hp).max(): break
    def density(bn, an):            # exit density in the incoming variable a, at new points
        A_, B_ = an * ca(an), bn * cb(bn)
        hp = 1 / (1 - .5 * A_ * ((1 / (A_[:, None] + B[None, :])) @ (cb(b) * wb * Hm))); hm = 1 / (1 - .5 * B_ * ((1 / (B_[:, None] + A[None, :])) @ (ca(a) * wa * Hp)))
        return .5 * cb(bn)[:, None] * A_[None, :] / (A_[None, :] + B_[:, None]) * hm[:, None] * hp[None, :]
    return a, wa, b, wb, density

def index(u1, u2, n1=1., n2=1., lam=0.):
    a, wa, b, wb, R1 = half_space(-u1, n1, lam); R2 = half_space(u2, n2, lam)[4]; w = (u1 - u2) / (1 - u1 * u2); G = 1 / np.sqrt(1 - w * w)
    me, mi = -u1 - a, -u1 + b; De, Di = G * (1 + w * me), G * (1 + w * mi); Me, Mi = (me + w) / (1 + w * me), (mi + w) / (1 + w * mi)
    A = R2(-(u2 + Me), u2 + Mi) * (wb / Di ** 2)[None, :]; B = R1(b, a) * wa[None, :]
    def L(s):
        T = (De ** -s)[:, None] * (A * (Di ** s)[None, :]) @ B; x = np.ones(len(a))
        for _ in range(400):
            y = T @ x; l = y.max(); y /= l
            if abs(y - x).max() < 1e-14: break
            x = y
        return l - 1
    p = 3 * u1 / (u1 - u2) - .01; q = p + .01; fp, fq = L(p), L(q)
    for _ in range(60):
        if fp == fq: break
        c = q - fq * (q - p) / (fq - fp); p, fp = q, fq; q, fq = c, L(c)
        if abs(q - p) < 1e-13: break
    return q

def modes(u, lam):
    N = len(lam); l = np.arange(1, N); J = np.diag(l / np.sqrt(4. * l * l - 1), 1); J = J + J.T
    al, V = np.linalg.eig(np.linalg.solve(u * np.eye(N) + J, np.diag(lam))); al = -al.real; al[np.argmin(abs(al))] = 0; return al, V.real

def legendre(N, x):
    P = np.zeros((N, len(x))); P[0] = 1; P[1] = x
    for l in range(1, N - 1): P[l + 1] = ((2 * l + 1) * x * P[l] - l * P[l - 1]) / (l + 1)
    return P * np.sqrt(2 * np.arange(N) + 1)[:, None]

def index_law(u1, u2, l1, l2):
    N = len(l1); a1, V1 = modes(u1, l1); a2, V2 = modes(u2, l2); F1 = V1[:, a1 <= 0]; F2 = V2[:, a2 > 0]; n = F1.shape[1] + F2.shape[1]
    x, g = np.polynomial.legendre.leggauss(3 * N); w = (u1 - u2) / (1 - u1 * u2); D = (1 + w * x) / np.sqrt(1 - w * w); M = (x + w) / (1 + w * x)
    B = legendre(n, x); A1 = (F1.T @ legendre(N, x)) * (u1 + x) * g @ B.T; C = (F2.T @ legendre(N, M)) * (u1 + x) * g
    A1 = A1 / np.linalg.norm(A1, axis=1)[:, None]
    def f(s):                       # sign of the determinant of the conditions, rows normalised
        A2 = (C * D ** (s - 3)) @ B.T; A = np.vstack([A1, A2 / np.linalg.norm(A2, axis=1)[:, None]])
        with np.errstate(all="ignore"): v = np.linalg.slogdet(A)[0]          # some linear algebra libraries set floating-point flags without need
        assert v in (-1., 1.); return v
    s0 = 3 * u1 / (u1 - u2); a, b = s0 - 2 * u1 ** 2 * (s0 - 1) / 3, s0 + .02 * u1 ** 2; fa = f(a)
    if fa == f(b): return float("nan")
    while b - a > 1e-13:
        c = (a + b) / 2
        if c in (a, b): break
        if f(c) == fa: a = c
        else: b = c
    return (a + b) / 2

def laws(N):
    l = np.arange(N); hg = lambda g: 1 - np.float_power(abs(g), l) * np.where((g < 0) & (l % 2 == 1), -1., 1.); mix = np.ones(N); mix[:3] = (0., 1.2, .9)
    return {"iso": np.where(l == 0, 0., 1.), "hg.5": hg(.5), "hg-.3": hg(-.3), "mix": mix, "diffusion": l * (l + 1) / 2.}

def third_order(trials=200):
    """G = theta eps^3 (h - (4 theta-1)/5) + ... for random rational lambda_1, lambda_2, lambda_3 on each side, exact."""
    K = 4
    def pm(a, b):
        r = [Q(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] += x * y
        return r
    def pa(a, b, c=1): return [(a[i] if i < len(a) else 0) + c * (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]
    def sm(A, B):
        R = [[Q(0)] for _ in range(K)]
        for i in range(K):
            for j in range(K - i): R[i + j] = pa(R[i + j], pm(A[i], B[j]))
        return R
    sa = lambda A, B, c=1: [pa(a, b, c) for a, b in zip(A, B)]; one = [[Q(1)], [Q(0)], [Q(0)], [Q(0)]]
    av = lambda p: sum((x / (i + 1) for i, x in enumerate(p) if i % 2 == 0), Q(0)); PL = [[Q(1)], [Q(0), Q(1)], [Q(-1, 2), Q(0), Q(3, 2)], [Q(0), Q(-3, 2), Q(0), Q(5, 2)]]
    def Linv(p, l):
        r = [Q(0)]
        for k in range(3, 0, -1):
            q = p + [Q(0)] * (k + 1 - len(p)); c = q[k] / PL[k][k]; p = pa(q, [c * x for x in PL[k]], -1); r = pa(r, [c / l[k] * x for x in PL[k]])
        assert not any(p); return r
    def psi(c, l):                  # the decaying mode for u = c eps, to order eps^3
        ps = [[Q(1)], None, None, None]; a = [Q(0)] * 4
        for n in range(1, 4):
            rhs = [Q(0)]
            for k in range(1, n): rhs = pa(pa(rhs, pm([Q(0), Q(1)], ps[n - k]), -a[k]), ps[n - k - 1], -a[k] * c)
            r0 = Linv(rhs, l); a[n] = (av(pm([Q(0), Q(1)], r0)) + (c if n == 1 else 0)) * 3 * l[1]; ps[n] = pa(r0, [Q(0), a[n] / l[1]], -1)
        return ps
    good = 0
    for _ in range(trials):
        th = Q(random.randint(1, 96), 97); h = Q(random.randint(-97, 97), 97); law = lambda: [0] + [Q(random.randint(10, 190), 97) for _ in range(3)]
        p1, p2 = psi(Q(1), law()), psi(th, law()); w1 = 1 - th; w3 = w1 * th; wm = [[Q(0)], [Q(0), w1], [Q(0)], [Q(0), w3]]
        E = sm([[Q(0)], [3 * th], [Q(0)], [3 * th * h]], [[Q(0), Q(1)], [w1 / 2, Q(0), -w1 / 2], [Q(0), Q(0), Q(0), w1 ** 2 / 3], [Q(0)]]); E2 = sm(E, E)
        Dq = sa(sa(sa(one, E), E2, Q(1, 2)), sm(E2, E), Q(1, 6)); w2 = sm(wm, wm); inv = sa(sa(sa(one, wm, -1), w2), sm(w2, wm), -1); M = sm([[Q(0), Q(1)], [w1], [Q(0)], [w3]], inv)
        pw = [one, M, sm(M, M)]; pw.append(sm(pw[2], M)); S = [[Q(0)]] * K
        for n in range(4):
            for k, cf in enumerate(p2[n]):
                if cf: S = sa(S, [[Q(0)]] * n + pw[k][:K - n], cf)
        g = [av(x) for x in sm(sm([[Q(0), Q(1)], [Q(1)], [Q(0)], [Q(0)]], p1), sm(Dq, S))]
        good += g[0] == g[1] == g[2] == 0 and g[3] == th * (h - (4 * th - 1) / 5)
    return good

XG, WG = np.polynomial.legendre.leggauss(80)
def big_G(e, th, h):
    def k(u):
        z = 3 * u + 0j
        for _ in range(40):
            d = (1 / cmath.tanh(z) - 1 / z - u) / (1 / z ** 2 - 1 / cmath.sinh(z) ** 2); z -= d
            if abs(d) < 1e-15: break
        return z
    u1, u2 = e, th * e; w = (u1 - u2) / (1 - u1 * u2); y = 3 * th * e * (1 + h * e * e); D = np.exp(y / w * (np.log(1 + w * XG) - np.log(1 - w * w) / 2))
    return .5 * np.sum(WG * (u1 + XG) / (1 + k(u1) * (u1 + XG)) * D / (1 + k(u2) * (u2 + (XG + w) / (1 + w * XG))))

if __name__ == "__main__":
    random.seed(5)
    for r in (4., 3., 2.):
        for u1 in (.3, .1, .03, .01): s = index(u1, u1 / r); print(f"iso {r:.0f} {u1} {s:.10f} {(s-3*r/(r-1))/u1**2:.5f}", flush=True)
    print(f"fast 4 0.5 {index(.5,.125):.7f}"); print(f"fast 3 0.9 {index(.9,.3):.7f}"); L = laws(48)["diffusion"]; print(f"fastdiffusion 4 0.5 {index_law(.5,.125,L,L):.5f}")
    L = laws(48)
    for name in ("hg.5/hg.5", "iso/hg.5", "mix/hg-.3"):
        a, b = name.split("/")
        for r in (4., 2.): s = index_law(.03, .03 / r, L[a], L[b]); print(f"law:{name} {r:.0f} 0.03 {s:.10f} {(s-3*r/(r-1))/.03**2:.4f}")
    for r in (4., 3.):
        for u1 in (.3, .1, .03): s = index_law(u1, u1 / r, L["diffusion"], L["diffusion"]); print(f"diffusion {r:.0f} {u1} {s:.8f} {(s-3*r/(r-1))/u1**2:.4f}")
    for r, n1, n2 in ((4., 1., 1.), (4., 5., 1.), (3., 1., 5.)):
        for u1 in (.3, .1, .03):
            u2 = u1 / r; d = 2e-5 * u1 * u1 * min(n1, n2); t = (index(u1, u2, n1, n2, d) - index(u1, u2, n1, n2, -d)) / (2 * d); t0 = 3 / (u1 - u2) * (1 / (3 * n1 * u1) + 1 / (3 * n2 * u2))
            print(f"time:{n1:.0f},{n2:.0f} {r:.0f} {u1} {t:.6g} {(t/t0-1)/u1**2:.3f}", flush=True)
    print(f"thirdorder 0 0 {third_order()} of 200 random laws: orders 0,1,2 vanish and order 3 is theta(h-(4theta-1)/5), exact")
    n = 64; z = .1 * np.exp(2j * np.pi * (np.arange(n) + .5) / n); mx = cs = 0.
    for th in (.01, .1, .25, .4, .55, .7, .85, .99):
        for h in (-1, -.5, 0, .5, 1):
            g = np.array([big_G(e, th, h) for e in z]) / th; mx = max(mx, abs(g).max()); cs = max(cs, sum(abs((g * z ** -k).mean()) * .01 ** (k - 5) for k in (5, 7, 9, 11)))
    print(f"circle 0 0 largest |G|/theta on |eps|=0.1: {mx:.4f} (bound 2.7); largest sum |c_n| 0.01^(n-5), n=5..11: {cs:.4f} (bound 2.8007)")
    print("RESULT program_two done")

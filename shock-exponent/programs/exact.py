"""Exact rational arithmetic used in the paper.
(a) Taylor series in eps of G(eps,theta,h)/theta (isotropic scattering), coefficients in Q[theta,h], orders up to eps^11 (Lemma 5.2).
(b) The chain of constants in the proof of Lemma 5.1, with logarithms enclosed by their series.
(c) The expansion of the equation int (1+w m)^(-s) (u1+m) dm = 0 of Kirk and Schneider (1987), their equation (30), to second order.
u1 = eps, u2 = theta eps, w = (u1-u2)/(1-u1 u2), y = q w = 3 theta eps (1 + h eps^2), k(u) = inverse of coth k - 1/k.
Polynomials are dictionaries {(power of theta, power of h, power of m): Fraction}; a series is a list over the powers of eps."""
from fractions import Fraction as Fr
import math

N = 11

def pmul(a, b):
    r = {}
    for (i, j, k), x in a.items():
        for (l, m, n), y in b.items():
            t = (i + l, j + m, k + n); r[t] = r.get(t, 0) + x * y
    return {k: v for k, v in r.items() if v}

def padd(a, b, c=1):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}

def zero(): return [{} for _ in range(N + 1)]

def mul(a, b):
    r = zero()
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j <= N: r[i + j] = padd(r[i + j], pmul(x, y))
    return r

def add(a, b, c=1): return [padd(x, y, c) for x, y in zip(a, b)]
def scale(a, c): return [{k: v * c for k, v in x.items()} for x in a]
def mono(order, key, c=1): r = zero(); r[order] = {key: Fr(c)}; return r
def one(): return mono(0, (0, 0, 0))

def inv1p(a):                       # 1/(1+a) for a = O(eps)
    r = one(); t = one()
    for _ in range(N): t = scale(mul(t, a), -1); r = add(r, t)
    return r

def bernoulli(n):
    B = [Fr(0)] * (n + 1); B[0] = Fr(1)
    for m in range(1, n + 1): B[m] = -sum(Fr(math.comb(m + 1, k)) * B[k] for k in range(m)) / (m + 1)
    return B

def inverse_langevin():             # coefficients of k(u) from coth k - 1/k = u
    B = bernoulli(N + 3); L = {2 * n - 1: Fr(2 ** (2 * n)) * B[2 * n] / math.factorial(2 * n) for n in range(1, (N + 3) // 2 + 1)}
    def pm(a, b):
        r = [Fr(0)] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if i + j <= N: r[i + j] += x * y
        return r
    k = [Fr(0)] * (N + 1); k[1] = Fr(3)
    for _ in range(N):
        p = k; k2 = pm(k, k); s = [Fr(0)] * (N + 1)
        for n in range(3, N + 1, 2): p = pm(p, k2); s = [a + L[n] * b for a, b in zip(s, p)]
        k = [-3 * a for a in s]; k[1] += 3
    return k

def average(p):                     # (1/2) int_{-1}^{1} dm
    r = {}
    for (i, j, k), v in p.items():
        if k % 2 == 0: r[(i, j)] = r.get((i, j), 0) + v / (k + 1)
    return {k: v for k, v in r.items() if v}

def part_a():
    kc = inverse_langevin(); k1 = zero(); k2 = zero()
    for n in range(1, N + 1):
        if kc[n]: k1[n] = {(0, 0, 0): kc[n]}; k2[n] = {(n, 0, 0): kc[n]}
    u1 = mono(1, (0, 0, 0)); u2 = mono(1, (1, 0, 0)); m = mono(0, (0, 0, 1))
    w = mul(add(u1, u2, -1), inv1p(scale(mul(u1, u2), -1)))
    y = add(mono(1, (1, 0, 0), 3), mono(3, (1, 1, 0), 3))
    wp = [one()]
    for n in range(N + 1): wp.append(mul(wp[-1], w))
    l = zero()                      # (log D)/w
    for n in range(1, N + 2):
        l = add(l, mul(wp[n - 1], mono(0, (0, 0, n), Fr((-1) ** (n + 1), n))))
        if 2 * n - 1 <= N: l = add(l, scale(wp[2 * n - 1], Fr(1, 2 * n)))
    yl = mul(y, l); ex = one(); t = one()
    for n in range(1, N + 1): t = scale(mul(t, yl), Fr(1, n)); ex = add(ex, t)
    kh = mul(k2, add(one(), mul(u2, w))); um = add(u1, m)
    psi1 = inv1p(mul(k1, um)); psi2 = inv1p(mul(mul(kh, um), inv1p(mul(w, m))))
    flux = mul(um, psi1); F = mul(mul(flux, ex), psi2)
    print("a flux_of_psi1_vanishes_to_order_%d %s" % (N, all(not average(p) for p in flux)))
    total = Fr(0); third = None
    for n in range(N + 1):
        c = average(F[n])
        if not c: continue
        assert all(i >= 1 for i, j in c)
        if n == 3: third = c
        s = sum(abs(v) for v in c.values()); print("a order_%d sum_of_moduli %.4f" % (n, float(s)))
        if n >= 5: total += s * Fr(1, 100) ** (n - 5)
    print("a order_3_is_theta(h-(4theta-1)/5)", third == {(1, 1): Fr(1), (2, 0): Fr(-4, 5), (1, 0): Fr(1, 5)})
    print("a sum_n>=5_of_moduli_times_0.01^(n-5) %.4f below_2.8007 %s" % (total, total < Fr(28007, 10000)))

def log_enclosure(x, n=60):         # log x = 2 artanh((x-1)/(x+1))
    t = (x - 1) / (x + 1); s = sum(2 * t ** (2 * k + 1) / (2 * k + 1) for k in range(n)); e = 2 * abs(t) ** (2 * n + 1) / (1 - t * t)
    return s - e, s + e

def exp_up(x): assert 0 <= x <= 1; return 1 + x + x * x

def part_b():
    e = Fr(1, 100); d1 = ((1 - e) - (1 + e) * log_enclosure(2 / (1 + e))[1]) / 2; d2 = (1 - log_enclosure(Fr(2))[1]) / 2
    print("b delta1 %.6f delta2 %.6f" % (d1, d2))
    sg = Fr(10001, 10000); sw = 1 / (1 - e * e); k3 = Fr(182, 100); cells = 200
    worst = Fr(0); mx = [Fr(0)] * 3; lin = [True] * 3
    for i in range(cells):          # theta in [t0,t1]; every term is taken at its worse end
        t0, t1 = Fr(i, cells), Fr(i + 1, cells); a = (1 - t0) * sw
        yw = 3 * (t1 * sg + a)                                                  # (y+3w)/eps
        A1 = max(3 * t1 + 3 * t1 * a, 3 * t1 + k3) + (3 + k3 * e * e) * yw      # constant part of the numerator /eps^3
        B1 = (3 + k3 * e * e) * (3 * t1 * sg + 2 * a)                           # coefficient of m /eps^2
        den = (1 - e) * (1 - (3 * e + k3 * e ** 3) * (1 - e))
        om = (A1 * e * (1 + e) + B1 * (Fr(1, 2) + e * e / 2)) / den             # osc log(1+j) /eps^2 on each of the two sets
        Om = (exp_up(om * e * e) - 1) / (e * e)
        q = (1 + Om * e * e) ** 2 * (1 - d1) * (1 - d2); assert q < 1
        X = Om * (1 + (1 + Om * e * e) * (1 - d2)) / (1 - q)                    # X /eps^2
        kd = k3 * t1 * t1 + 3 * t1 * a * sg; kh = 3 + kd * e * e                # (khat - 3 theta eps)/(theta eps^3), khat/(theta eps)
        A2 = max(3 + kd, 3 + kh * (3 * t1 * sg + a)); B2 = 3 * sg * (a + kh * t1)
        den2 = (1 - e) * (1 - e * (1 + 2 * t1) * sg * sg)
        lo = (2 * A2 * e + B2 / 2) / den2                                       # osc log(1+Y) /(theta eps^2)
        oY = exp_up(3 * t1 * sg * e * 2 * e + t1 * lo * e * e) * lo             # osc Y /(theta eps^2)
        E = X * oY * (1 + e) ** 2 / 8; worst = max(worst, E)                    # |E1| /(theta eps^4)
        mx = [max(p, r) for p, r in zip(mx, (om, X, oY))]
        for j, (v, b) in enumerate(((om, (Fr(33, 10), Fr(16, 10))), (X, (Fr(217, 10), Fr(105, 10))), (oY, (Fr(185, 100), Fr(32, 10))))):
            lin[j] = lin[j] and v <= b[0] + b[1] * t0
    print("b largest_osc_log(1+j)/eps^2 %.4f X/eps^2 %.4f osc_Y/(theta_eps^2) %.4f" % tuple(mx))
    print("b linear_bounds_3.3+1.6theta,21.7+10.5theta,1.85+3.2theta", all(lin), lin)
    print("b largest_E1/(theta_eps^4) %.4f" % worst)
    print("b sign_condition_20.25-2.81*0.01>E1", Fr(2025, 100) - Fr(281, 100) * e > worst, "constant 3(20.25+0.01) = %.2f" % (3 * (Fr(2025, 100) + e)))

def part_c():
    # odd part of (1+wm)^(-s) (u1+m) to order eps^3 with s = a + b eps^2, w = w1 eps + w3 eps^3; all in Q for sample values of theta
    ok = True
    for num in range(1, 60):
        t = Fr(num, 60); w1 = 1 - t; w3 = w1 * t; a = 3 / (1 - t); b = -Fr(3, 5) * t * (1 + t) / (1 - t)
        first = 1 - a * w1 / 3
        third = -(b * w1 + a * w3) / 3 + a * (a + 1) / 2 * w1 ** 2 / 3 - a * (a + 1) * (a + 2) / 6 * w1 ** 3 / 5
        ok = ok and first == 0 and third == 0
    print("c equation_30_of_Kirk_Schneider_second_order_coefficient_is_-(3/5)theta(1+theta)/(1-theta)", ok)

if __name__ == "__main__":
    part_a(); part_b(); part_c(); print("RESULT exact done")

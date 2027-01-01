"""Surface inequality and box criterion for the open lines in space and imaginary time (floating point).
part 1: random graphs, boxes, ends: left side <= right side for |V| <= 2t; control |V| <= 8t
part 2: ring of 8 sites with staggered site energies: lower bound of the criterion against the exact charge gap
part 3: the integral J(E) used for the decay of the lines
usage: python3 box_test.py [seed]"""
import sys
from itertools import combinations
import numpy as np
from math import pi, sqrt, log, exp, erfc

class System:
    """all sectors by explicit matrices of the operators b_x (no code shared with gap_test.py)"""
    def __init__(s, M, N, T, V, eps, mu=0.):
        s.M = M; s.T = T; lab = {n: [frozenset(c) for c in combinations(range(M), n)] for n in (N - 1, N, N + 1)}
        idx = {n: {c: i for i, c in enumerate(lab[n])} for n in lab}; s.E = {}; s.U = {}
        for n in lab:
            H = np.zeros((len(lab[n]),) * 2)
            for c, i in idx[n].items():
                H[i, i] = sum(eps[x] - mu for x in c) + sum(V[x, y] for x, y in combinations(sorted(c), 2))
                for x in c:
                    for y in range(M):
                        if y not in c and T[x, y]: H[i, idx[n][c - {x} | {y}]] -= T[x, y]
            s.E[n], s.U[n] = np.linalg.eigh(H)
        f = s.U[N][:, 0]; f = f * np.sign(f.sum()); s.f = f; s.E0 = s.E[N][0]
        lo = np.zeros((len(lab[N - 1]), M)); up = np.zeros((len(lab[N + 1]), M))
        for c, i in idx[N].items():
            for x in range(M):
                if x in c: lo[idx[N - 1][c - {x}], x] += f[i]
                else: up[idx[N + 1][c | {x}], x] += f[i]
        s.lo = s.U[N - 1].T @ lo; s.up = s.U[N + 1].T @ up
        s.wl = s.E[N - 1] - s.E0; s.wu = s.E[N + 1] - s.E0
        s.n = (lo ** 2).sum(0); s.k = lo.T @ lo; s.gap = s.wl[0] + s.wu[0]
    def G(s, x, tx, y, ty):
        """time-ordered <b*(x,tx) b(y,ty)>"""
        if tx >= ty: return float((s.lo[:, x] * np.exp(-(tx - ty) * s.wl)) @ s.lo[:, y])
        return float((s.up[:, y] * np.exp(-(ty - tx) * s.wu)) @ s.up[:, x])

gx, gw = np.polynomial.legendre.leggauss(24)
def rhs(S, B, s1, s2, x, tx, y, ty):
    g = S.G(x, tx, y, ty); tot = 0.
    for z in B:
        P = S.G(x, tx, z, s2) * S.G(z, s2, y, ty); tot += 2 * sqrt(g * max(0, 1 - S.n[z]) * P) - P
        P = S.G(x, tx, z, s1) * S.G(z, s1, y, ty); tot += 2 * sqrt(g * S.n[z] * P) - P
    cuts = sorted({s1, s2, tx} | ({ty} if s1 < ty < s2 else set()))
    for a, b in zip(cuts, cuts[1:]):
        for u, w in zip(gx, gw):
            sg = (a + b) / 2 + u * (b - a) / 2; w = w * (b - a) / 2
            for z in B:
                for q in range(S.M):
                    if q not in B and S.T[z, q]:
                        o = S.G(x, tx, z, sg) * S.G(q, sg, y, ty); i = S.G(x, tx, q, sg) * S.G(z, sg, y, ty); k = S.k[z, q]
                        tot += w * S.T[z, q] * (o + 2 * sqrt(g * k * o) + 2 * sqrt(g * k * i) - i)
    return g, tot

def part1(rng, vmax, count):
    worst = 9e9; bad = 0
    for _ in range(count):
        M = int(rng.integers(3, 7)); N = int(rng.integers(1, M)); T = np.zeros((M, M)); V = np.zeros((M, M))
        for x in range(M):
            for y in range(x + 1, M):
                if y == x + 1 or rng.random() < .4:
                    T[x, y] = T[y, x] = rng.random() + .05
                    V[x, y] = V[y, x] = vmax * T[x, y] * (rng.choice([-1, 1]) if rng.random() < .5 else 2 * rng.random() - 1)
        S = System(M, N, T, V, rng.normal(size=M) * rng.choice([0, 1, 4]))
        B = [int(v) for v in rng.permutation(M)[:int(rng.integers(1, M))]]; x = B[0]; s1, s2 = -2 * rng.random() - .01, 2 * rng.random() + .01; tx = 0.
        y = int(rng.integers(M)); ty = float(rng.normal() * 2)
        if y in B and s1 <= ty <= s2: ty = s2 + rng.random()
        g, r = rhs(S, B, s1, s2, x, tx, y, ty); q = (r - g) / g
        worst = min(worst, q); bad += q < -1e-7
    return worst, bad

def part2():
    ok = True
    for U in (12., 16., 24., 40.):
        M = 8; T = np.zeros((M, M)); V = np.zeros((M, M))
        for x in range(M): T[x, (x + 1) % M] = T[(x + 1) % M, x] = 1; V[x, (x + 1) % M] = V[(x + 1) % M, x] = 2
        eps = np.array([U / 2 * (-1) ** x for x in range(M)]); S0 = System(M, 4, T, V, eps)
        mu = (S0.wu[0] - S0.wl[0]) / 2; S = System(M, 4, T, V, eps, mu); best = 0
        for t in np.linspace(.1, 1.5, 15):
            q = 0
            for x in (0, 1):
                a = 0.; b = sqrt((1 - S.n[x]) * S.G(x, 0, x, t)) + sqrt(S.n[x] * S.G(x, 0, x, -t))
                for lo, hi in ((-t, 0), (0, t)):
                    for u, w in zip(gx, gw):
                        sg = (lo + hi) / 2 + u * (hi - lo) / 2; w = w * (hi - lo) / 2
                        for z in ((x + 1) % M, (x - 1) % M):
                            g0 = S.G(x, 0, x, sg); a += w * g0; b += w * sqrt(S.k[x, z]) * (sqrt(g0) + sqrt(S.G(x, 0, z, sg)))
                q = max(q, b + sqrt(a + b * b) if a + 2 * b < 1 else 1)
            if q < 1: best = max(best, 4 / t * log(1 / q))
        ok &= best <= S.gap + 1e-9
        print(f"  staggered energy {U:4.0f} t: bound from the box {best:7.3f} <= exact charge gap {S.gap:7.3f}")
    return ok

def part3(rng):
    err = 0.; ok = True
    for _ in range(60):
        gam = rng.random() * 2 + .2; l = rng.random() * 4 + .5; a = gam / (2 * l); s = rng.random() * l; E = gam + rng.random() * 3
        t = np.linspace(-12 / sqrt(a), 12 / sqrt(a), 200001)
        for e in (E, -E):
            direct = np.trapezoid(np.exp(1j * t * e - a * t * t) / (t - 1j * s), t) / (2j * pi) if s > .05 else None
            closed = exp(-s * e + a * s * s) * .5 * erfc((2 * a * s - e) / (2 * sqrt(a)))
            if direct is not None: err = max(err, abs(direct - closed))
            r = exp(-s * e + a * s * s) - closed if e > 0 else closed
            ok &= -1e-12 <= r <= .5 * exp(-e * e / 4 / a) + 1e-12
    return err, ok

def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); ok = True
    w, bad = part1(rng, 2., 300); ok &= bad == 0
    print(f"part 1, |V| <= 2t: 300 boxes, {bad} violations, smallest (right - left)/left = {w:.2e}  {'pass' if bad == 0 else 'FAIL'}")
    w, bad = part1(rng, 8., 500); ok &= bad > 0
    print(f"  control, |V| <= 8t: 500 boxes, {bad} violations, smallest {w:.2e}  {'fails as it must' if bad else 'CONTROL DID NOT FAIL'}")
    print("part 2, ring of 8, V = 2t, half filling"); ok &= part2()
    err, good = part3(rng); ok &= good and err < 1e-6
    print(f"part 3, integral J: direct against closed form {err:.1e}; remainders inside the stated bounds: {good}")
    print("PASS" if ok else "FAILED"); sys.exit(0 if ok else 1)
main()

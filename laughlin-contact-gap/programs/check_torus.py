"""Floating-point test of the formulas of the paper on small tori (not part of the proof).

All operators are matrices on the Fock space of the lowest Landau level of a torus. One particle is an operator c_a, a an integer,
at the position a*delta of the guiding-centre lattice, with c_(a+N_phi) = phase * c_a; every shape and every twist is allowed.
None of the kernels of the paper is used to build the matrices, so an error in a formula of the paper would show.
Usage: python3 -I check_torus.py three | four | period9
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction
from functools import lru_cache
import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
KM, DM = 11, 13
fact = math.factorial


def certificate(name):
    """Gram matrices in the normalisation of the paper, as floats"""
    c = json.load(open(os.path.join(HERE, '..', 'certificate', name)))
    out = {}
    for t, F in c['families'].items():
        rows = ['T' if a == 'T' else tuple(a) for a in F['basis']]
        s = [1.0 if a == 'T' else math.sqrt(fact(a[0]) * fact(a[1])) for a in rows]
        low = F['low']
        out[int(t)] = (rows, np.array([[float(Fraction(int(low[max(i, j)][min(i, j)]), 2 ** c['q'])) / (s[i] * s[j])
                                        for j in range(len(rows))] for i in range(len(rows))]))
    return out


@lru_cache(None)
def rotation(k, l, e2):
    """R(k,l;e2)"""
    e = l + e2 - k
    if e < 0 or e2 < 0:
        return 0.0
    s = Fraction(0)
    for j in range(min(k, l) + 1):
        m = e2 - k + j
        if m >= 0:
            s += Fraction((-1) ** m, fact(j) * fact(k - j) * fact(l - j) * fact(m) * 8 ** j * 3 ** (k + l - j + m))
    root = math.exp(.5 * (math.lgamma(k + 1) + math.lgamma(l + 1) + math.lgamma(e + 1) + math.lgamma(e2 + 1) + (k + l) * math.log(8)))
    return float(s * Fraction(2) ** 200) * 2.0 ** -200 * root if s else 0.0


def hermite(nmax, x):
    x = np.asarray(x, float)
    h = np.zeros((nmax + 1,) + x.shape)
    h[0] = np.pi ** -.25 * np.exp(-x * x / 2)
    if nmax:
        h[1] = math.sqrt(2) * x * h[0]
    for n in range(2, nmax + 1):
        h[n] = math.sqrt(2 / n) * x * h[n - 1] - math.sqrt((n - 1) / n) * h[n - 2]
    return h


def displaced(k, l, square):
    """|<k|D(beta)|l>|, square = |beta|^2, and its bound by the sum of moduli"""
    c = [(-1) ** (l - j) * math.sqrt(fact(k) * fact(l)) * square ** ((k + l - 2 * j) / 2) / (fact(j) * fact(k - j) * fact(l - j))
         for j in range(min(k, l) + 1)]
    return abs(sum(c)) * math.exp(-square / 2), sum(map(abs, c)) * math.exp(-square / 2)


class Torus:
    """Periods g2*tau and g2 in the units z = r/(sqrt2 l); area pi*N_phi."""

    def __init__(s, flux, tau, twist=0., shift=0., Nmax=4):
        s.n0, s.tau, s.twist, s.shift = flux, tau, twist, shift
        s.g2 = math.sqrt(math.pi * flux / tau.imag)
        s.dl = math.sqrt(2) * math.pi / s.g2
        s.k1 = 2 * math.pi * tau.real
        s.lat = [(p, q, s.g2 * abs(p * tau + q)) for p in range(-9, 10) for q in range(-9, 10) if (p, q) != (0, 0)]
        s.lam = min(g for _, _, g in s.lat)
        s.zeta = sum(math.exp(-g * g / 4) for _, _, g in s.lat)
        s.zeta1 = sum(math.exp(-g * g / 2) for _, _, g in s.lat)
        s.states, s.index = {}, {}
        for N in range(Nmax + 1):
            s.states[N] = [[] for _ in range(flux)]
            for c in itertools.combinations_with_replacement(range(flux), N):
                s.states[N][sum(c) % flux].append(c)
            s.index[N] = [{c: i for i, c in enumerate(l)} for l in s.states[N]]
        s.memo_c, s.memo_T, s.memo_A = {}, {}, {}

    def phase(s, a, p):
        return np.exp(1j * (p * s.twist + s.k1 * (p * (a + s.shift) + s.n0 * p * p / 2)))

    def phase_n(s, P, p, n):
        return np.exp(1j * (n * p * s.twist + s.k1 * (p * (P + n * s.shift) + n * s.n0 * p * p / 2)))

    def c(s, N, K, a):
        """c_a from N particles with momentum K to N-1 particles with momentum K-a"""
        if (N, K, a) not in s.memo_c:
            source, target = s.states[N][K], s.index[N - 1][(K - a) % s.n0]
            r, q, v = [], [], []
            for i, x in enumerate(source):
                n = x.count(a)
                if n:
                    y = list(x)
                    y.remove(a)
                    r.append(target[tuple(y)])
                    q.append(i)
                    v.append(math.sqrt(n))
            s.memo_c[N, K, a] = sp.csr_matrix((v, (r, q)), shape=(len(target), len(source)))
        return s.memo_c[N, K, a]

    def pair_weights(s):
        n0 = s.n0
        W = int(14 / s.dl / math.sqrt(2) / n0) + 2
        w = np.zeros((2 * n0, n0), complex)
        for J in range(2 * n0):
            for b in range(n0):
                a = (J - b) % n0
                for q in range(-W, W + 1):
                    B = b + q * n0
                    w[J, b] += math.exp(-((J - 2 * B) * s.dl) ** 2 / 4) * np.pi ** -.25 * s.phase(b, q) * s.phase(a, (J - B - a) // n0)
        return w * math.sqrt(s.dl / math.sqrt(2))

    def T(s, N, K):
        """the pair operators T_J, 0 <= J < 2 N_phi"""
        if (N, K) not in s.memo_T:
            w, out = s.pair_weights(), []
            for J in range(2 * s.n0):
                m = np.zeros((len(s.states[N - 2][(K - J) % s.n0]), len(s.states[N][K])), complex)
                for b in range(s.n0):
                    if abs(w[J, b]) > 1e-18:
                        m += w[J, b] * (s.c(N - 1, (K - b) % s.n0, (J - b) % s.n0) @ s.c(N, K, b)).toarray()
                out.append(m)
            s.memo_T[N, K] = out
        return s.memo_T[N, K]

    def A(s, N, K, dmax=DM):
        """list over 0 <= P < 3 N_phi of the arrays A_D, D <= dmax"""
        if (N, K, dmax) not in s.memo_A:
            out, n0 = [], s.n0
            W = (9 + math.sqrt(2 * dmax)) * math.sqrt(6) / s.dl
            for P in range(3 * n0):
                ys = np.arange(int((P - W) // 3), int((P + W) // 3) + 2)
                h = hermite(dmax, (P - 3 * ys) * s.dl / math.sqrt(6))
                m = np.zeros((dmax + 1, len(s.states[N - 3][(K - P) % n0]), len(s.states[N][K])), complex)
                if m.shape[1]:
                    for i, y in enumerate(ys):
                        q, y0 = divmod(int(y), n0)
                        p, J = divmod(P - int(y), 2 * n0)
                        X = s.phase(y0, q) * s.phase_n(J, p, 2) * (s.c(N, K, y0).T @ s.T(N - 1, (K - y0) % n0)[J].T).T
                        m += h[:, i][:, None, None] * X[None]
                out.append(m * math.sqrt(s.dl * math.sqrt(1.5)))
            s.memo_A[N, K, dmax] = out
        return s.memo_A[N, K, dmax]

    def A_at(s, N, K, P, dmax=DM):
        q, P0 = divmod(P, 3 * s.n0)
        return s.phase_n(P0, q, 3) * s.A(N, K, dmax)[P0]

    def F(s, N, K, J):
        """array F_(k,D) at the pair index J"""
        n0, target = s.n0, (K - J) % s.n0
        W = (9 + math.sqrt(2 * KM)) * math.sqrt(6) / s.dl
        vs = np.arange(int((J - W) // 2), int((J + W) // 2) + 2)
        h = hermite(KM, (J - 2 * vs) * s.dl / math.sqrt(6))
        out = np.zeros((KM + 1, DM + 1, len(s.states[N - 2][target]), len(s.states[N][K])), complex)
        for i, v in enumerate(vs):
            q, v0 = divmod(int(v), n0)
            A = s.A_at(N, K, J + int(v))
            if A.shape[1]:
                create = np.conj(s.phase(v0, q)) * s.c(N - 2, target, v0).T.toarray()
                out += h[:, i][:, None, None, None] * np.einsum('ij,djk->dik', create, A)[None]
        return out * math.sqrt(s.dl * math.sqrt(1.5))

    def four(s, K, nmax, Q):
        """N = 4: the row vectors with |.|^2 summed to S_(d,e), d + e <= nmax"""
        n0 = s.n0
        W = (9 + math.sqrt(2 * nmax)) * 2 * math.sqrt(3) / s.dl
        ws = np.arange(int((Q - W) // 4), int((Q + W) // 4) + 2)
        h = hermite(nmax, (Q - 4 * ws) * s.dl / (2 * math.sqrt(3)))
        out = np.zeros((nmax + 1, nmax + 1, len(s.states[4][K])), complex)
        for i, w in enumerate(ws):
            q, w0 = divmod(int(w), n0)
            A = s.A_at(3, (K - w0) % n0, Q - int(w), nmax)
            if A.shape[1]:
                out += h[:, i][None, :, None] * (s.phase(w0, q) * (s.c(4, K, w0).T @ A[:, 0, :].T).T)[:, None, :]
        return out * math.sqrt(2 * s.dl / math.sqrt(3))

    def H(s, N, K):
        d = len(s.states[N][K])
        return sum((m.conj().T @ m for m in s.T(N, K)), np.zeros((d, d), complex)) if N >= 2 else np.zeros((d, d), complex)

    def image_term(s, G, N, K, variant='right'):
        """the term (iv) of the normal order, by the formula of the paper"""
        n0, d = s.n0, len(s.states[N][K])
        total = np.zeros((d, d), complex)
        r = np.linspace(-26, 26, 2601)
        hr = hermite(KM, r)
        for p in range(-2, 3):
            hs = hermite(KM, r - 2 * p * n0 * s.dl / math.sqrt(6))
            for q in range(-4, 5):
                if (p, q) == (0, 0) or 2 * (s.g2 * abs(p * s.tau - q)) ** 2 / 3 > 75:
                    continue
                M = (hr * np.exp(-1j * math.sqrt(6) / (3 * s.dl) * (2 * math.pi * q - s.k1 * p) * r)[None]) @ hs.T * (r[1] - r[0])
                for P in range(3 * n0):
                    A = s.A(N, K)[P]
                    if not A.shape[1]:
                        continue
                    f = np.exp(2j * math.pi * q * P / 3) * np.conj(
                        np.exp(1j * (p * s.twist + s.k1 * (p * (P / 3 + s.shift) + n0 * p * p / 2))))
                    B = s.A_at(N, K, P + (p * n0 if variant == 'right' else -p * n0))
                    for rows, g in G.values():
                        for i, a in enumerate(rows):
                            if a != 'T':
                                total += f * A[a[1]].conj().T @ sum(g[i, j] * M[a[0], c[0]] * B[c[1]]
                                                                    for j, c in enumerate(rows) if c != 'T')
        return total


def phi(D):
    return math.exp(-D + D * math.log(D) - math.lgamma(D + 1)) if D else 1.


def least(M):
    return np.linalg.eigvalsh((M + M.conj().T) / 2)[0]


bad = 0


def report(name, value, bound, wanted=True):
    """prints the bound, not the rounding errors, so that the output does not depend on the machine"""
    global bad
    good = (value < bound) if wanted else (value > bound)
    bad += not good
    print(f'   {name:66s} {"<" if wanted else ">"} {bound:.0e}  {"OK" if good else "FAIL, value %.2e" % value}', flush=True)


def test(t, N, K, nmax=30, images=True):
    n0, H, T, G = t.n0, t.H(N, K), t.T(N, K), certificate('torus.json')
    d = len(H)
    size = lambda M: float(np.abs(M).max())
    gram = np.zeros((2 * n0, 2 * n0), complex)                      # <0|T_J T_J'^+|0>
    for k in range(n0):
        X = np.vstack([m if m.shape[0] else np.zeros((1, len(t.states[2][k]))) for m in t.T(2, k)])
        gram += X @ X.conj().T
    ev = np.linalg.eigvalsh(gram)
    report('spectrum of V_T: distance from {0} and [1-zeta, 1+zeta]', max(min(abs(x), max(abs(x - 1) - t.zeta, 0)) for x in ev), 1e-10)
    C2 = sum((gram[J, L] * T[J].conj().T @ T[L] for J in range(2 * n0) for L in range(2 * n0) if (J - L) % n0 == 0),
             np.zeros((d, d), complex))
    C4 = sum(T[J].conj().T @ t.H(N - 2, (K - J) % n0) @ T[J] for J in range(2 * n0)) if N >= 4 else 0 * H
    S = [sum(A[D].conj().T @ A[D] for A in t.A(N, K, 46)) for D in range(47)]
    report('H^2 = C_2 + sum_D 2(-1/2)^D S_D + C_4', size(H @ H - C2 - C4 - sum(2 * (-.5) ** D * S[D] for D in range(47))), 1e-11)
    report('S_1 = 0', size(S[1]), 1e-20)
    square = np.zeros((d, d), complex)
    for J in range(2 * n0):
        F = t.F(N, K, J)
        for rows, g in G.values():
            X = np.array([T[J] if a == 'T' else F[a[0], a[1]] for a in rows])
            square += np.einsum('aij,ab,bik->jk', X.conj(), g, X, optimize=True)
    k_D, eps = np.zeros(DM + 1), np.zeros(DM + 1)
    bound = lru_cache(None)(lambda k, l: sum(min(1, displaced(k, l, 2 * g * g / 3)[1]) for _, _, g in t.lat))
    for rows, g in G.values():
        for i, a in enumerate(rows):
            if a != 'T':
                k_D[a[1]] += g[i, i]
                for j, c in enumerate(rows):
                    if c == 'T':
                        k_D[a[1]] += 2 * g[i, j]
                    else:
                        eps[a[1]] += abs(g[i, j]) * bound(a[0], c[0])
    rest = square - G[0][1][0, 0] * H - sum(k_D[D] * S[D] for D in range(DM + 1))
    if N == 4:
        u = [t.four(K, nmax, K + j * n0) for j in range(4)]
        for n in range(nmax + 1):
            for rows, g in G.values():
                for j in range(4):
                    U = {a: u[j][a[1], n - a[1]] for a in rows if a != 'T' and a[1] <= n}
                    for i, a in enumerate(rows):
                        if a in U:
                            v = sum(g[i, m] * rotation(a[0], c[0], n - c[1]) * U[c] for m, c in enumerate(rows) if c in U)
                            rest = rest - np.outer(U[a].conj(), v)
    if images:
        accuracy = 1e-8 if N == 3 else 1e-5                        # N = 4: the sum over n is cut at nmax
        report('normal order of the squares, (i)-(v), images included', size(rest - t.image_term(G, N, K)), accuracy)
        report('the same with the image shifted the wrong way', size(rest - t.image_term(G, N, K, 'wrong')), accuracy, wanted=False)
    cut = 0 if N == 3 else 1e-5
    bracket = sum(eps[D] * S[D] for D in range(DM + 1))
    report('image term between -sum eps_D S_D and +sum eps_D S_D', -min(least(bracket - rest), least(bracket + rest)), 1e-11 + cut)
    z, kp, km = t.zeta, 1 + t.zeta1, 1 - t.zeta1
    report('price (P3) of S_D, D <= 13', -min(least(1.5 / phi(D) * (kp * H + kp ** 2 / (km * (1 - z)) * C4) - S[D]) for D in range(DM + 1)), 1e-11)
    if N == 4:
        E = []
        for n in range(nmax + 1):
            w = [math.sqrt(math.comb(n, i) * (2 / 3) ** i * (1 / 3) ** (n - i)) for i in range(n + 1)]
            E.append(.5 * sum(np.outer(v.conj(), v) for v in (sum(w[i] * u[j][i, n - i] for i in range(n + 1)) for j in range(4))))
        x = t.lam ** 2 / 4
        om = [1 - math.exp(-x) * sum(x ** i / fact(i) for i in range(n + 1)) for n in range(nmax + 1)]
        report('E_n = 0 for odd n', max(size(E[n]) for n in range(1, nmax + 1, 2)), 1e-20)
        report('C_4 >= sum omega_n E_n', -least(C4 - sum(om[n] * E[n] for n in range(nmax + 1))), 1e-11)
        report('C_4 >= sum E_n without the weights fails', -least(C4 - sum(E)), 1e-2, wanted=False)
        price = 4 * kp ** 2 * H + 8 * kp ** 4 / (km ** 2 * (1 - z)) * C4
        report('price (P4) of S_(d,e), d + e <= 12', -min(least(price / (phi(i) * phi(e)) - sum(
            np.outer(u[j][i, e].conj(), u[j][i, e]) for j in range(4))) for i in range(13) for e in range(13 - i)), 1e-10)
    energies = np.linalg.eigvalsh(H)
    print(f'   lowest positive energy {min(x for x in energies if x > 1e-9):.5f}')
    if t.lam >= 9:
        report('H^2 - K >= 0.4716 H', -least(H @ H - square - .4716 * H), 1e-11)
        report('H^2 - K >= 0.6 H fails', -least(H @ H - square - .6 * H), 1e-2, wanted=False)


if __name__ == '__main__':
    hexagonal = complex(.5, math.sqrt(3) / 2)
    CASES = {'three': [(7, 1j, .3, .2, 3, (0, 3), 0), (8, complex(.31, 1.1), 1.1, .35, 3, (1,), 0), (14, hexagonal, .4, .1, 3, (0, 5), 0)],
             'four': [(8, 1j, 0., 0., 4, (0,), 30), (9, complex(.37, .95), .7, .15, 4, (2,), 30)],
             'period9': [(23, hexagonal, 0., 0., 3, (0, 1), 0), (24, complex(.45, .92), .9, .3, 3, (7,), 0)]}
    for flux, tau, twist, shift, N, Ks, nmax in CASES[sys.argv[1]]:
        t = Torus(flux, tau, twist, shift, N)
        print(f'N_phi = {flux}, tau = {tau.real:.2f}+{tau.imag:.2f}i, twist ({twist}, {shift}), N = {N}, shortest period {t.lam:.2f} sqrt2 l')
        for K in Ks:
            print(f'  momentum {K}, dimension {len(t.states[N][K])}')
            test(t, N, K, nmax)
    print('RESULT check_torus', sys.argv[1], 'OK' if bad == 0 else f'FAIL ({bad})')

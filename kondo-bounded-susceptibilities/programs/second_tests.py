"""Program two: separately written tests (exact spectra in the basis of ordered_basis.py). Usage: second_tests.py lemmas|variation
 lemmas:     comparison with free electrons for random parameters, with controls in which a hypothesis is violated;
             scattering amplitude and its derivative formula; twisted trace inequality in a transverse field with the insertion Q^-
 variation:  the chain rule (19) for the second derivative in a uniform field. Floating point."""
import math
import os
import sys
import numpy as np
import scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import chain, finish, log_free, log_trace, memory
from ordered_basis import Impurity, annihilators

rng, bad = np.random.default_rng(20261224), 0


def controls():
    """J = 0 and U = 0 against one-body formulas."""
    t = np.array([1.41, 1, 1])
    K, A = Impurity(4, "K"), Impurity(4, "A")
    e1 = K.log_trace(K.H(t, .6), 3.) - math.log(2) - 2 * log_free(chain(t, .6), 3.)
    h = np.zeros((5, 5))
    h[1:, 1:] = chain(t, .6)
    h[0, 1] = h[1, 0] = -.8
    h[0, 0] = -.3
    e2 = A.log_trace(A.H(t, .6, V=.8, ed=-.3), 3.) - 2 * log_free(h, 3.)
    print("free controls (J=0, U=0) within 1e-9:", max(abs(e1), abs(e2)) < 1e-9)
    return K, A, max(abs(e1), abs(e2)) >= 1e-9


def gap_kondo(S, b, t, ef, J, u):
    h, P = chain(t, ef), np.zeros((S.n, S.n))
    P[0, 0] = 1
    right = u[0] / 2 + sum(log_free(h + s * J / 4 * P - s * np.diag(u) / 2, b) - log_free(h + s * J / 4 * P, b) for s in (1, -1)) / b
    H = S.H(t, ef, J)
    return right - (S.log_trace(H, b, -S.W(u)) - S.log_trace(H, b)) / b


def gap_anderson(S, b, t, ef, V, ed, U, u):
    right = 0
    for s, level in ((1, ed), (-1, ed + U)):
        h = np.zeros((S.n + 1,) * 2)
        h[1:, 1:] = chain(t, ef)
        h[0, 1] = h[1, 0] = -V
        h[0, 0] = level
        right += (log_free(h - s * np.diag(np.r_[u[0], u]) / 2, b) - log_free(h, b)) / b
    H = S.H(t, ef, V=V, ed=ed, U=U)
    return right - (S.log_trace(H, b, -S.W(u)) - S.log_trace(H, b)) / b


def lemmas(K, A):
    bad, n = 0, 4
    gk, ga, c1, c2, c3 = [], [], [], [], []
    for k in range(60):
        t, ef, J, b = rng.uniform(.4, 1.6, n - 1), rng.uniform(-1.9, 1.9), rng.uniform(-4, 6), rng.choice([.7, 3, 9, 25])
        u = np.sort(rng.random(n))[::-1] * rng.choice([.1, 1, 4])
        gk.append(gap_kondo(K, b, t, ef, J, u))
        U, V, ed = rng.uniform(0, 8), rng.uniform(.3, 1.5), rng.uniform(-6, 2)
        ga.append(gap_anderson(A, b, t, ef, V, ed, U, u))
        if k < 40:
            v = np.zeros(n)
            v[rng.integers(1, n)] = 2.
            c1.append(gap_kondo(K, b, t, ef, abs(J), v))
            c2.append(gap_anderson(A, b, t, ef, V, ed, -U, u))
            c3.append(gap_anderson(A, b, t, ef, V, ed, U, v))
    print("comparison, 60 random cases each: smallest (free - true), Kondo %.2e, Anderson not below -1e-9: %s" % (min(gk), min(ga) > -1e-9))
    print("controls that must fail: field not monotone %.2f (Kondo) %.2f (Anderson), U < 0 %.2f" % (min(c1), min(c3), min(c2)))
    bad += min(gk) < -1e-9 or min(ga) < -1e-9 or max(min(c1), min(c2), min(c3)) > -1e-3
    memory()
    S = Impurity(3, "K")
    C = annihilators(S)
    r1 = r2 = err = 0
    for k in range(12):
        t, ef, J = rng.uniform(.5, 1.5, 2), rng.uniform(-1.8, 1.8), rng.choice([.5, 2, 6, -2])
        b, u = float(rng.choice([2, 6, 12])), rng.uniform(-.8, .8, 3)
        M, dg = S.H(t, ef, J)
        e, U = np.linalg.eigh(M.toarray() + np.diag(dg - S.W(u)))
        e -= e[0]
        p = np.exp(-b * e)
        p /= p.sum()
        X = {q: U.T @ C[q] @ U for q in C}
        for s in (0, 1):
            h = chain(t, ef) - (1 - 2 * s) * np.diag(u) / 2
            for i, z in enumerate(1j * np.pi * (2 * np.arange(40) + 1) / b):
                D = (p[:, None] + p[None, :]) / (z + e[:, None] - e[None, :])
                R = np.linalg.inv(z * np.eye(3) - h)
                G00 = (X[s, 0] ** 2 * D).sum()
                T = (G00 - R[0, 0]) / R[0, 0] ** 2
                if i < 3:
                    G = np.array([[(X[s, a] * X[s, c] * D).sum() for c in range(3)] for a in range(3)])
                    err = max(err, abs(G - R - T * np.outer(R[:, 0], R[0])).max())
                r1, r2 = max(r1, abs(T * R[0, 0].imag) / 2), max(r2, abs(T) / (abs(J) / 4 + 9 * J * J / 8 / abs(z)))
    print("Lemma 5: G = R + R T R within 1e-9: %s; |T||Im G|/2 <= %.3f; |T|/(J/4 + 9J^2/(8|w|)) <= %.3f" % (err < 1e-9, r1, r2))
    bad += err > 1e-9 or r1 > 1 or r2 > 1
    t, ef, J, b, u = np.array([1.2, .9]), .5, 2., 4., np.array([.3, .2, -.1])
    H = S.H(t, ef, J)
    h = [chain(t, ef) - s * np.diag(u) / 2 for s in (1, -1)]

    def logZ(x):
        return S.log_trace((H[0], H[1] - S.W(u) - x * S.nu[2]), b) - log_free(h[0] - x * np.diag([0, 0, 1.]), b) - log_free(h[1], b)
    e, U = np.linalg.eigh(H[0].toarray() + np.diag(H[1] - S.W(u)))
    p = np.exp(-b * (e - e[0]))
    p /= p.sum()
    X0, total = (U.T @ C[0, 0] @ U) ** 2, 0
    for m in range(400):
        z = 1j * np.pi * (2 * m + 1) / b
        R = np.linalg.inv(z * np.eye(3) - h[0])
        T = ((X0 * ((p[:, None] + p[None, :]) / (z + e[:, None] - e[None, :]))).sum() - R[0, 0]) / R[0, 0] ** 2
        total += 2 * (T * R[0, 2] * R[2, 0]).real
    num = (logZ(1e-4) - logZ(-1e-4)) / 2e-4
    print("Lemma 5(a): derivative of log Z %.6f, formula %.6f" % (num, total))
    bad += abs(num - total) > 1e-5
    kap = np.array([1., 1., .4])
    down = [C[1, j].T @ C[0, j] for j in range(3)]
    low, sm = np.inf, S.Sm.toarray()
    for ef, J, b, hh in ((0., 2., 8., .3), (1.1, 1., 8., .15), (-.7, 4., 12., .4)):
        t, v = np.array([1., 1.]), 2 * math.sin(math.acos(-ef / 2))
        H = S.H(t, ef, J)
        Q = sm + sum(kap[j] * down[j] for j in range(3))
        K0 = H[0].toarray() + np.diag(H[1]) - hh * (Q + Q.T) / 2
        e, U = np.linalg.eigh(K0)
        p = np.exp(-b * (e - e[0]))
        val, L0, best = abs(p @ (U.T @ Q @ U).diagonal()) / p.sum(), log_trace(K0, b), np.inf
        for a in (0., .3, .7, 1.2, 2.):
            r, m = b / 2, 24
            F = lambda x: a * np.maximum(0, np.log(r / np.sqrt(x * x + .5 + np.arange(3) ** 2 / v ** 2)))
            tw = lambda f, sg: sm * math.exp(sg * f[0]) + sum(kap[j] * math.exp(sg * f[j]) * down[j] for j in range(3))
            cost = 0
            for x in (np.arange(m) + .5) * r / m:
                f, du = F(x), (F(x + 1e-5) - F(x - 1e-5)) / 2e-5
                Hy = S.H(t, ef, J, y=np.r_[np.cosh(np.diff(f) / 2) - 1, 0])
                D = hh * (tw(f, 1) + tw(f, 1).T + tw(f, -1) + tw(f, -1).T) / 4
                for sg in (1, -1):
                    cost += r / m * (log_trace(Hy[0].toarray() + np.diag(Hy[1] - sg * S.W(du)) - D, b) - L0) / b
            bound = np.linalg.norm(tw(F(0.), -1), 2) * math.exp(cost)
            best, low = min(best, bound), min(low, bound - val)
        print("Lemma 4 in a transverse field: E_F=%4.1f J=%g h=%.2f: |<Q^->| = %.4f, best of five twisted bounds %.4f" % (ef, J, hh, val, best))
    return bad + (low < -1e-6)


def variation():
    """The bath [[h1, -eps s/2],[0, h1]] has the corner function G + eps (s/2) G' exactly (not hermitian)."""
    def logZ(eps, b, J, h1, linear):
        m, e0 = len(h1), np.eye(len(h1))[0]
        if linear:
            hb = [np.block([[h1, -eps * s / 2 * np.eye(m)], [np.zeros((m, m)), h1]]) for s in (1, -1)]
            left, right = np.r_[e0, 0 * e0], np.r_[e0, e0]
        else:
            hb, left, right = [h1 - eps * s / 2 * np.eye(m) for s in (1, -1)], e0, e0
        q = len(left)
        a = []
        for i in range(2 * q):
            M = np.eye(1)
            for k in range(2 * q):
                M = np.kron(M, np.array([[0, 1.], [0, 0]]) if k == i else (np.diag([1., -1.]) if k < i else np.eye(2)))
            a.append(np.kron(M, np.eye(2)))
        H = sum(hb[s][i, j] * a[s * q + i].T @ a[s * q + j] for s in (0, 1) for i in range(q) for j in range(q))
        al = [sum(left[i] * a[s * q + i] for i in range(q)) for s in (0, 1)]
        ar = [sum(right[i] * a[s * q + i].T for i in range(q)) for s in (0, 1)]
        I = np.eye(1 << (2 * q))
        SZ, SP = np.kron(I, np.diag([.5, -.5])), np.kron(I, np.array([[0, 1.], [0, 0]]))
        H = H - eps * SZ + J * (SZ @ (ar[0] @ al[0] - ar[1] @ al[1]) / 2 + (SP @ ar[1] @ al[0] + SP.T @ ar[0] @ al[1]) / 2)
        return math.log(np.trace(sl.expm(-b * H))) - sum(np.log1p(np.exp(-b * np.linalg.eigvals(x).real)).sum() for x in hb)
    b, J, h1, d = 2.5, 1.7, np.array([[.4]]), 2e-2
    second = lambda lin: (logZ(d, b, J, h1, lin) + logZ(-d, b, J, h1, lin) - 2 * logZ(0, b, J, h1, lin)) / d ** 2 / b
    direct, Q = second(False), second(True)
    S = Impurity(1, "K")
    M, dg = S.H(np.array([]), -.4, J)
    e, U = np.linalg.eigh(M.toarray() + np.diag(dg))
    p = np.exp(-b * (e - e[0]))
    p /= p.sum()
    X0, total = (U.T @ annihilators(S)[0, 0] @ U) ** 2, 0
    for m in range(600):
        z = 1j * np.pi * (2 * m + 1) / b
        g = 1 / (z - .4)
        T = ((X0 * ((p[:, None] + p[None, :]) / (z + e[:, None] - e[None, :]))).sum() - g) / g ** 2
        total += 8 * (T * g ** 3).real
    print("chain rule (19): second derivative %.5f, formula %.5f (part with T G'' %.5f)" % (direct, Q - total / 4 / b, -total / 4 / b))
    return abs(direct - Q + total / 4 / b) > 2e-3 * abs(direct)


if __name__ == "__main__":
    if sys.argv[1] == "lemmas":
        K, A, bad = controls()
        bad += lemmas(K, A)
    else:
        bad += variation()
    finish(bad)

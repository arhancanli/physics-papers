"""Test in floating point (not part of the proof): Lemma 4.3 and the expansion in Proposition 4.1 on a ring of four sites, two copies (256 states).
States: Gibbs states of a real translation-invariant spin Hamiltonian with hopping, a field and three extra terms.  One direction only.   python twist_formulas.py"""
import numpy as np
n = 4; D = 2 ** n; rng = np.random.default_rng(3); I2 = np.eye(2); sp = np.array([[0, 1.], [0, 0]]); sz = np.diag([.5, -.5]); one = np.eye(D)
def at(o, x):
    m = np.eye(1)
    for j in range(n): m = np.kron(m, o if j == x else I2)
    return m
Sp = [at(sp, x) for x in range(n)]; Sm = [a.T for a in Sp]; Sz = [at(sz, x) for x in range(n)]
def ham(eps, h):
    H = -h * sum(Sz)
    for x in range(n):
        y, z = (x + 1) % n, (x + 2) % n
        H = H - (Sp[x] @ Sm[y] + Sm[x] @ Sp[y]) + eps * (Sz[x] @ Sz[y] + .7 * (Sp[x] @ Sm[z] + Sm[x] @ Sp[z]) + .4 * Sz[x] @ (Sp[y] @ Sm[z] + Sm[y] @ Sp[z]))
    return H
c1 = lambda a: np.kron(a, one); c2 = lambda a: np.kron(one, a); mom = 2 * np.pi * np.arange(n) / n
W = [[c1(Sp[x]) @ c2(Sm[y]) for y in range(n)] for x in range(n)]
T = [c1(Sp[x] @ Sm[(x + 1) % n] + Sp[(x + 1) % n] @ Sm[x]) + c2(Sp[x] @ Sm[(x + 1) % n] + Sp[(x + 1) % n] @ Sm[x]) for x in range(n)]
def J(x): i = -1j * (W[x][(x + 1) % n] - W[(x + 1) % n][x]); return i + i.conj().T
worst = 0.
for eps, h, beta in ((0, -.3, 60), (.3, -.8, 1.5), (.3, 0., 3), (.1, -1.2, 8)):
    H = ham(eps, h); w, U = np.linalg.eigh(H); q = np.exp(-beta * (w - w[0])); rho = (U * q / q.sum()) @ U.T; Om = np.kron(rho, rho); K0 = c1(H) + c2(H)
    ex = lambda A: np.sum(Om.T * A); com = lambda a: H @ a - a @ H
    four = lambda K: np.array([sum(np.trace(rho @ K(x, y)) * np.exp(1j * p * (x - y)) for x in range(n) for y in range(n)) / n for p in mom]).real
    a = four(lambda x, y: Sp[x] @ Sm[y]); c = four(lambda x, y: Sm[x] @ Sp[y]); u1 = four(lambda x, y: Sm[x] @ com(Sp[y])); u2 = four(lambda x, y: Sp[x] @ com(Sm[y])); z = -2 * np.trace(rho @ Sz[0])
    worst = max(worst, abs(c - a - z).max()); v = rng.random(n); Y = sum(v * v); r = np.arange(n)
    for kind in ("real", "imaginary"):
        b = rng.normal(size=n); bc = b if kind == "real" else -1j * b; tau = np.ones(n) if kind == "real" else (-1.) ** r; f = v * tau
        k = np.array([np.mean(bc * np.exp(1j * mom * l)) for l in range(n)]); X = sum(f[x] * k[l] * W[x][(x - l) % n] for x in range(n) for l in range(n)); X = X + X.conj().T
        Jv = sum(f[x] * J(x) for x in range(n)); P = np.array([[abs(np.sum(f * np.exp(1j * (p - q) * r))) ** 2 / Y for q in mom] for p in mom]); g = lambda F: Y / n ** 2 * sum(P[i, j] * F(i, j) for i in range(n) for j in range(n))
        br = (lambda i, j: (b[i] + b[j]) * (np.sin(mom[i]) + np.sin(mom[j]))) if kind == "real" else (lambda i, j: (b[j] - b[i]) * (np.cos(mom[j]) - np.cos(mom[i])))
        f1 = g(lambda i, j: a[i] * c[j] * br(i, j)); m1 = .5 * ex(X @ (K0 @ X - X @ K0) - (K0 @ X - X @ K0) @ X).real; f2 = g(lambda i, j: (b[i] ** 2 + b[j] ** 2) * (a[i] * u1[j] + c[i] * u2[j]))
        d1, d2 = abs(ex(X @ Jv).real - f1), abs(m1 - f2); worst = max(worst, d1, d2); nx = np.linalg.norm(X, 2); lam, Q = np.linalg.eigh(X); so = m1 - 2 * f1 + .5 * sum(f[x] ** 2 * ex(T[x]).real for x in range(n)); out = []
        for s in (.1 / nx, .01 / nx):                                    # weak measurement with outcome +-, twist -+ s f(x): exact energy change / s^2
            E = 0.
            for o in (1, -1):
                K = (Q * np.sqrt((1 + 2 * o * s * lam) / 2)) @ Q.conj().T; E += ex(K @ (K0 + sum(np.sin(-o * s * f[x]) * J(x) + (1 - np.cos(s * f[x])) * T[x] for x in range(n))) @ K).real
            out.append((E - ex(K0).real) / s ** 2)
        print("eps %.1f h %.1f %-9s formula errors %.0e %.0e   energy change/s^2 %.5f %.5f   second order %.5f" % (eps, h, kind, d1, d2, out[0], out[1], so)); assert abs(out[1] - so) < 1e-3 * (1 + abs(so))
print("RESULT twist_formulas %s" % ("OK" if worst < 1e-10 else "FAIL")); assert worst < 1e-10

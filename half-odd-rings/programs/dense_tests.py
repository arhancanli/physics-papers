# Heisenberg rings, program two: full matrices from Kronecker products; nothing is shared with ring_levels.py.
# Checks: E(b) >= E(0) for random fields on the bonds (Proposition 2.6), the inequality for the 2 x 2 minors on strands (Proposition 2.5),
# the energy and the expectation of the twist and the magnetisation of a segment (Section 5).
# Control: the ring with coupling 1/2 between second neighbours must violate the bound 2/n.   Floating point; a test, not a proof.
import numpy as np, itertools, resource, sys
from math import comb
rng = np.random.default_rng(5); bad = []
def spin(S2):
    S = S2 / 2; m = S - np.arange(S2 + 1); z = np.diag(m).astype(complex); p = np.zeros((S2 + 1, S2 + 1), complex)
    for i in range(S2): p[i, i + 1] = np.sqrt(S * (S + 1) - m[i + 1] * (m[i + 1] + 1))
    return (p + p.conj().T) / 2, (p - p.conj().T) / 2j, z
def site(o, j, n):
    d = o.shape[0]; return np.kron(np.kron(np.eye(d**j), o), np.eye(d**(n - j - 1)))
def ring(S2, n, second=0.0):
    ops = [[site(o, j, n) for o in spin(S2)] for j in range(n)]
    H = sum(ops[j][a] @ ops[(j + 1) % n][a] for j in range(n) for a in range(3))
    if second: H = H + second * sum(ops[j][a] @ ops[(j + 2) % n][a] for j in range(n) for a in range(3))
    return H, ops
def check(name, ok):
    print(name, "ok" if ok else "BAD", flush=True)
    if not ok: bad.append(name)
for S2, n in ((1, 4), (1, 6), (1, 8), (3, 4)):
    H, ops = ring(S2, n); e0 = np.linalg.eigvalsh(H)[0]; w = 9
    for _ in range(12):
        b = rng.normal(size=n) * rng.choice([.1, .5, 1.5])
        Hb = H + sum(-b[i] * (ops[i][2] + ops[(i + 1) % n][2]) for i in range(n)) + np.eye(len(H)) * (b @ b) / 2
        w = min(w, np.linalg.eigvalsh(Hb)[0] - e0)
    check("fields S=%g n=%d: smallest E(b)-E(0) = %.2e" % (S2 / 2, n, w), w > -1e-9)
for S2, n in ((1, 8), (2, 4), (3, 4)):
    L = S2 * n; d = S2 + 1; H, _ = ring(S2, n); e, v = np.linalg.eigh(H)
    sg = np.array([(-1)**sum(c[0::2]) for c in itertools.product(range(d), repeat=n)]); worst = 9; cnt = 0
    for t in (.3, 1., 3.):
        K = np.real((v * np.exp(-t * (e - e[0]))) @ v.conj().T) * sg[:, None] * sg[None, :]
        check("  entries of the heat kernel >= 0, S=%g n=%d t=%g" % (S2 / 2, n, t), K.min() > -1e-12)
        def idx(A):                                               # a set of strands -> index of the spin state and its weight
            c = [0] * n
            for s in A: c[s // S2] += 1
            w = 1.; i = 0
            for x in c: w /= np.sqrt(comb(S2, x)); i = i * d + x
            return i, w
        D = lambda A, B: (lambda p, q: p[1] * q[1] * K[p[0], q[0]])(idx(A), idx(B))
        for _ in range(4000):
            k = rng.integers(0, L - 1); s = rng.permutation(L); I = set(s[:k].tolist()); i, j = int(s[k]), int(s[k + 1])
            p = D(I, I) * D(I | {i, j}, I | {i, j}); q = D(I | {i}, I | {i}) * D(I | {j}, I | {j}); w = D(I | {i}, I | {j})**2
            worst = min(worst, (4 * q * w - (p - q - w)**2) / (p + q + w)**2); cnt += 1
    check("minors S=%g n=%d (%d random ones): smallest normalised 4qw-(p-q-w)^2 = %.2e" % (S2 / 2, n, cnt, worst), worst > -1e-9)
for S2, n, l in ((1, 8, 5), (3, 4, 2), (1, 6, 4)):
    H, ops = ring(S2, n); S = S2 / 2; e, v = np.linalg.eigh(H); psi = v[:, 0]; ex = lambda X: np.vdot(psi, X @ psi); one = np.eye(len(H))
    U = np.diag(np.exp(1j * sum(2 * np.pi * (j + 1) / l * np.real(np.diag(ops[j][2])) for j in range(l)))); M = sum(ops[j][2] for j in range(l))
    u = ex(U); shifted = -ex(U @ np.diag(np.exp(-2j * np.pi * np.real(np.diag(M)) / l)))
    en = np.real(ex(U.conj().T @ (H - e[0] * one) @ U)); bound = l * (1 - np.cos(2 * np.pi / l)) * 2 / 3 * S * (S + 1)
    mag = np.real(ex(M @ (H - e[0] * one) @ M)); m2 = np.real(ex(M @ M)) / l**2
    check("twist S=%g n=%d l=%d: |<U>-shifted|=%.0e  energy %.4f<=%.4f  |<U>|^2 %.4f<=%.4f  segment %.4f<=%.4f" % (S, n, l, abs(u - shifted), en, bound, abs(u)**2, np.pi**2 * m2, mag, 2 / 3 * S * (S + 1)),
          abs(u - shifted) < 1e-9 and en <= bound + 1e-9 and abs(u)**2 <= np.pi**2 * m2 + 1e-9 and mag <= 2 / 3 * S * (S + 1) + 1e-9)
H, _ = ring(1, 8, .5); e = np.linalg.eigvalsh(H)
check("control, second neighbours with coupling 1/2, n=8: n*(E1-E0) = %.1e violates the bound 2" % abs(8 * (e[1] - e[0])), 8 * (e[1] - e[0]) < 1e-9)
print("memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)))
print("RESULT dense_tests:", "ALL OK" if not bad else "BAD %s" % bad); raise SystemExit(len(bad) > 0)

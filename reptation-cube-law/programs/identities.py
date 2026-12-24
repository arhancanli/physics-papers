"""The exact identities of the proof, tested on short chains (floating point; a test, not part of any proof).
Separate code from exact_chain.py: the states are kept in a dictionary, linear systems are solved by sparse LU."""
import itertools, math, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl

def test(n, z):
    r = z + 1.; rho = z / r; W = n - 1 + 2 / r; w = 1 / W; w0 = w / r; Sb = rho * n / 2; qb = 2 * rho * (1 - rho) * w
    a = np.array([1 - w0 - w * y for y in range(n)])
    st = [(e, x) for e in itertools.product((0, 1), repeat=n) for x in range(n) if e[x]]; ix = {s: i for i, s in enumerate(st)}
    I, J, V = [], [], []; d = np.zeros(len(st))
    for (e, x), i in ix.items():
        for b in range(n - 1):
            if e[b] != e[b + 1]:
                f = list(e); f[b], f[b + 1] = f[b + 1], f[b]; y = b + 1 if x == b else b if x == b + 1 else x
                I.append(i); J.append(ix[(tuple(f), y)]); V.append(1.); d[i] += 1
        for s in (0, n - 1):
            f = list(e); f[s] = 1 - f[s]; rate = 1. if e[s] else float(z); d[i] += rate
            if not (e[s] and s == x): I.append(i); J.append(ix[(tuple(f), x)]); V.append(rate)
    L = sp.csc_matrix(sp.csr_matrix((V, (I, J)), shape=(len(st),) * 2) - sp.diags(d)); G = sl.splu(-L).solve
    E = np.array([s[0] for s in st]); x = np.array([s[1] for s in st]); mu = np.prod(np.where(E == 1, rho, 1 - rho), axis=1)
    K = np.array([sum(s[0][:s[1]]) for s in st]); X = E @ a - Sb; Phi = K + .5 - Sb - X; le = (x == 0) * 1.; ri = (x == n - 1) * 1.
    walls = (E[:, 1:] != E[:, :-1]).sum(1); ends = 2 * z - (z - 1) * (E[:, 0] + E[:, -1]); q = w * w * (walls + ends / r**2)
    outL = -.5 - (Sb + X - a[0]); outR = .5 + (E @ a[::-1] - a[0])                                   # values of Phi after the exit
    res = {"drift of Phi (Lemma 3.1)": abs(L @ Phi + le * outL + ri * outR).max(),
           "drift of Phi^2 - int q": abs(L @ Phi**2 + le * outL**2 + ri * outR**2 - q).max()}
    m1 = mu * le; PR = G(ri); P = m1 @ PR; T = G(np.ones(len(st)))
    res["mass of nu"] = abs(m1 @ T - Sb); res["Lemma 5.3"] = abs(P * (2 * Sb - 1 + w0) + 2 * (m1 @ (X * PR)) - w0 * (rho - P))
    c1 = .5 - w0; res["sum of Phi_0^2"] = abs(mu @ Phi**2 - sum(np.prod(np.where(np.array(c) == 1, rho, 1 - rho)) *
        (((np.array(c) @ a)**3 + (np.array(c) @ a[::-1])**3) / 3 - sum(c) / 12) for c in itertools.product((0, 1), repeat=n)))
    # test function of Section 6 and identity (6.4)
    M = 2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1); M[0, 0] = M[-1, -1] = 1 + r; kap = np.linalg.eigvalsh(M)[0]; b = math.acos(1 - kap / 2)
    ph = np.cos(b * (np.arange(1, n + 1) - (n + 1) / 2)); res["eigenvector of the walk"] = abs(M @ ph - kap * ph).max()
    be = math.sqrt(2 * kap / qb); Y = (E - rho) @ ph; v = Phi + Sb; Psi = Y * np.exp(-be * v)
    pL = (Y - ph[0]) * np.exp(-be * (outL + Sb)); pR = (Y - ph[-1]) * np.exp(-be * (outR + Sb)); e = L @ Psi + le * pL + ri * pR
    h, psi = Psi, pL - Psi; h2 = h + psi; gX = G(le * X); PL = G(le)
    lhs = .5 * m1 @ (G(le * X * h2) + X * h2 * PL - X * G(le * h2) - h2 * gX)
    rhs = m1 @ (X * psi) - m1 @ (X * psi * PR) + m1 @ (X * (G(ri * pR) - h * PR)) - mu @ (gX * e); res["identity (6.4)"] = abs(lhs - rhs)
    return res

if __name__ == "__main__":
    worst = 0
    for z in (2, 4, 6):
        for n in (3, 5, 7, 9):
            res = test(n, z); worst = max(worst, max(res.values())); print("z=%d n=%d " % (z, n) + ", ".join("%s %.0e" % t for t in res.items()), flush=True)
    print("RESULT identities, largest error %.1e: %s" % (worst, "passed" if worst < 1e-9 else "FAILED")); sys.exit(0 if worst < 1e-9 else 1)

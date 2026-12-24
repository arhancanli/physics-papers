"""Wilson's numerical renormalisation without the use of symmetries: chi_loc(T) (field 1e-7 on the impurity spin) and
T chi_imp(T) at half filling. Bath: density (4-E^2)^(1/2) (half chain) or (4-E^2)^(-1/2) (ring), logarithmic grid with
ratio 3, 60 states kept, 24 steps. Floating point; the grid is a further approximation."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import finish, memory

RATIO, STEPS, KEEP, FIELD = 3., 24, 60, 1e-7
nodes, weights = np.polynomial.legendre.leggauss(60)


def wilson_chain(power):
    """Hoppings of the chain equivalent to the bath with density |4-E^2|^power on the grid."""
    edge = np.concatenate([[2.], 2 * RATIO ** (-np.arange(1, 40.)), [0.]])
    E, W = [], []
    for a, b in zip(edge[1:], edge[:-1]):
        x = .5 * (b - a) * nodes + .5 * (a + b)
        r = np.abs(4 - x * x) ** power * weights * .5 * (b - a)
        E.append((r * x).sum() / r.sum())
        W.append(r.sum())
    E, W = np.array(E + [-e for e in E]), np.array(W + W)
    v = np.sqrt(W) / np.linalg.norm(np.sqrt(W))
    Q, t = [v], []
    for _ in range(STEPS):
        x = E * Q[-1]
        for _ in range(3):
            for q in Q:
                x = x - q * (q @ x)
        t.append(np.linalg.norm(x))
        Q.append(x / t[-1])
    return np.array(t)


cu, cd = np.zeros((4, 4)), np.zeros((4, 4))
cu[0, 1] = cu[2, 3] = cd[0, 2] = 1
cd[1, 3] = -1
P, I4 = np.diag([1., -1, -1, 1]), np.eye(4)
Sz, Sp = np.diag([.5, -.5]), np.array([[0, 1.], [0, 0]])
sz, sp = .5 * (cu.T @ cu - cd.T @ cd), cu.T @ cd


def run(t, J):
    """Rows (T, chi_loc, <(S^z_tot)^2>); J = None: electrons alone."""
    if J is None:
        H, S, St, Pi, A = np.zeros((4, 4)), np.zeros((4, 4)), sz.copy(), P.copy(), [cu, cd]
    else:
        S = np.kron(Sz, I4)
        H = J * (np.kron(Sz, sz) + .5 * (np.kron(Sp, sp.T) + np.kron(Sp.T, sp))) - FIELD * S
        St, Pi, A = S + np.kron(np.eye(2), sz), np.kron(np.eye(2), P), [np.kron(np.eye(2), c) for c in (cu, cd)]
    out = []
    for n in range(STEPS):
        e, U = np.linalg.eigh(H)
        e -= e[0]
        S, St, T = U.T @ S @ U, U.T @ St @ U, .6 * t[n]
        p = np.exp(-e / T)
        p /= p.sum()
        out.append((T, np.diag(S) @ p / FIELD, (St * St).sum(0) @ p))
        k = min(KEEP, len(e))
        while k < len(e) and k < KEEP + 14 and e[k] - e[k - 1] < 1e-3 * t[n]:
            k += 1
        e, U, S, St = e[:k], U[:, :k], S[:k, :k], St[:k, :k]
        Pi, A = U.T @ Pi @ U, [U.T @ a @ U for a in A]
        H = np.kron(np.diag(e), I4)
        for a, c in zip(A, (cu, cd)):
            x = np.kron(a.T @ Pi, c)
            H -= t[n] * (x + x.T)
        A, S = [np.kron(Pi, c) for c in (cu, cd)], np.kron(S, I4)
        St, Pi = np.kron(St, I4) + np.kron(np.eye(k), sz), np.kron(Pi, P)
        memory()
    return np.array(out)


bad = 0
for name, power, couplings in (("half chain", .5, (2., 1.4, 1., .8, .65, -1.)), ("ring", -.5, (4., 3., 2., -1.))):
    t = wilson_chain(power)
    free = run(t, None)
    print("%s; T = %s" % (name, " ".join("%.0e" % x for x in free[2::3, 0])))
    pts = []
    for J in couplings:
        o = run(t, J)
        diff = o[:, 2] - free[:, 2]
        mean = .5 * (diff[1:] + diff[:-1])
        print("J=%5.2f chi_loc   %s" % (J, " ".join("%.3g" % x for x in o[2::3, 1])))
        print("        T chi_imp %s" % " ".join("%.4f" % x for x in mean[2::3]))
        if J > 0:
            pts.append((1 / J, np.log(o[-1, 1])))
            bad += abs(o[-1, 1] / o[-4, 1] - 1) > .02 or abs(mean[-1]) > 1e-2
        else:
            bad += o[-1, 1] < 1e3
    print("slopes of log chi_loc against 1/J at the lowest temperature: %s" % " ".join("%.2f" % ((b[1] - a[1]) / (b[0] - a[0])) for a, b in zip(pts, pts[1:])))
finish(bad)

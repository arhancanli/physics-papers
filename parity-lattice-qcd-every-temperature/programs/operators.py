"""Random SU(3) fields on a torus 4 x 2 x 2 x 2: behaviour of observables under the reflection of the space axis s.
Quark averages are summed over the torus. 'odd': mean 0 in every translation invariant state. 'even': no statement."""
import itertools, sys
import numpy as np
from lattice import Torus, GAM, G5, dg, rss

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
L = Torus((4, 2, 2, 2), 3)
I = np.eye(L.n)
bad = 0


def wilson(U, M, mu, alpha):
    t = L.hops(U, alpha)
    G = {f: np.linalg.inv(L.wilson(U, M, f * mu, alpha)) for f in (1, -1)}
    T = lambda X, f: np.trace(np.kron(X, I) @ G[f])
    J = lambda a, f: 0.5 * np.trace((np.kron(np.eye(4) - GAM[a], t[a]) - np.kron(np.eye(4) + GAM[a], dg(t[a]))) @ G[f])
    both = lambda f: f(1) + f(-1)
    return {"singlet g5": both(lambda f: T(G5, f)), "triplet g5": T(G5, 1) - T(G5, -1), "scalar": both(lambda f: T(np.eye(4), f)),
            "spin (s,x)": both(lambda f: T(1j * GAM[0] @ GAM[2], f)), "current along s": both(lambda f: J(0, f)),
            "quark density": both(lambda f: J(1, f)), "density of u minus d": J(1, 1) - J(1, -1)}


def staggered(U, m, alpha):
    t = L.hops(U, alpha)
    eta = [L.sign(lambda x, a=a: sum(x[:a])) for a in range(4)]
    G = np.linalg.inv(L.staggered(U, m, alpha))
    C = [0.5 * eta[a] @ (t[a] + dg(t[a])) for a in range(4)]
    g5 = 0
    for p in itertools.permutations(range(4)):
        g5 = g5 + np.linalg.det(np.eye(4)[list(p)]) / 24 * C[p[0]] @ C[p[1]] @ C[p[2]] @ C[p[3]]
    return {"taste singlet g5": np.trace(g5 @ G), "scalar": np.trace(G), "quark density": np.trace(C[1] @ G), "current along s": np.trace(C[0] @ G)}


def gluons(U):
    sh, sites = L.shift, L.sites
    def path(x, steps):
        W = np.eye(3, dtype=complex)
        for a in steps:
            ax, d = abs(a) - 1, 1 if a > 0 else -1
            if d > 0:
                W, x = W @ U[ax][x], sh(x, ax)
            else:
                x = sh(x, ax, -1)
                W = W @ dg(U[ax][x])
        return W
    F = {}
    for a, b in itertools.permutations(range(4), 2):
        for x in sites:
            p, q = a + 1, b + 1
            X = sum(path(x, s) for s in ((p, q, -p, -q), (q, -p, -q, p), (-p, -q, p, q), (-q, p, q, -p))) / 4
            X = (X - dg(X)) / 2
            F[a, b, x] = X - np.trace(X) / 3 * np.eye(3)
    sp, tm = (0, 2, 3), 1                              # space axes, time axis
    cyc = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    B = {(i, x): F[sp[j], sp[k], x] for i, j, k in cyc for x in sites}
    E = {(i, x): F[tm, sp[i], x] for i in range(3) for x in sites}
    DD = lambda H, j, k, x: 0.5 * (U[sp[j]][x] @ H[k, sh(x, sp[j])] @ dg(U[sp[j]][x]) - dg(U[sp[j]][sh(x, sp[j], -1)]) @ H[k, sh(x, sp[j], -1)] @ U[sp[j]][sh(x, sp[j], -1)])
    curl = lambda H: sum(np.trace((DD(H, j, k, x) - DD(H, k, j, x)) @ H[i, x]) for i, j, k in cyc for x in sites)
    loop = np.mean([np.trace(path(x, (2,) * L.dims[1])) for x in sites if x[1] == 0])
    return {"tr E.B": sum(np.trace(E[i, x] @ B[i, x]) for i in range(3) for x in sites), "tr (D x B).B": curl(B), "tr (D x E).E": curl(E),
            "tr B.B": sum(np.trace(B[i, x] @ B[i, x]) for i in range(3) for x in sites), "Polyakov loop": loop}


def show(name, f, want):
    global bad
    U = L.random_field(rng)
    a, b, txt = f(U), f(L.reflect(U)), []
    for k in a:
        sc = max(abs(a[k]), abs(b[k]))
        s = "odd" if abs(a[k] + b[k]) < 1e-9 * sc else "even" if abs(a[k] - b[k]) < 1e-9 * sc else "neither"
        txt.append("%s: %s (%.0e)" % (k, s, sc))
        if s != want.get(k, s) or sc < 1e-9:
            bad += 1
            txt[-1] += " BAD"
    print(name, "|", "; ".join(txt))


pi = np.pi
q = {"singlet g5": "odd", "triplet g5": "even", "scalar": "even", "spin (s,x)": "odd", "current along s": "odd", "quark density": "even", "density of u minus d": "odd"}
show("gluons", gluons, {"tr E.B": "odd", "tr (D x B).B": "odd", "tr (D x E).E": "odd", "tr B.B": "even", "Polyakov loop": "even"})
show("(T) M = 2.3, mu = 0.1, thermal", lambda U: wilson(U, 2.3, 0.1, pi), q)
show("(T) M = 0.5, mu = 0.2, angle pi + pi/3", lambda U: wilson(U, 0.5, 0.2, pi + pi / 3), q)
q0 = {k: v for k, v in q.items() if k not in ("triplet g5", "density of u minus d")}
show("(W) M = 4.5, angle pi + pi/3", lambda U: {k: v for k, v in wilson(U, 4.5, 0.0, pi + pi / 3).items() if k in q0}, q0)
show("(S) m = 0.1, angle pi + pi/3", lambda U: staggered(U, 0.1, pi + pi / 3), {"taste singlet g5": "odd", "scalar": "even", "quark density": "even", "current along s": "odd"})
print("RESULT", "ok" if bad == 0 else "FAIL")
print("memory %.0f MB" % rss(), file=sys.stderr)

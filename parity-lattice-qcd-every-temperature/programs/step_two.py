"""Section 5: the formula (5.2) that moves a changed determinant into one slice, the equations of motion in slices (V = 1)
with their contact terms, and the count of the solutions of B phi = 0 in a box (Lemma 5.2)."""
import sys
import numpy as np
from lattice import Torus, dg, rel, rss, unitary

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
ok = True
for M, mu in ((2.0, 0.2), (0.0, 0.15), (3.3, 0.05)):
    L = Torus((4, 3, 2, 1), 2)
    per, N, alpha = L.n // 4, 4, np.pi
    U = L.random_field(rng, axial=False)
    D = L.wilson(U, M, mu, alpha)
    R = np.linalg.inv(D)
    # (5.2): two links of slice b = 2 changed
    U2 = [dict(u) for u in U]
    for ax, x in ((1, (2, 0, 0, 0)), (2, (2, 1, 1, 0))):
        U2[ax][x] = unitary(rng, 2, True)
    D2 = L.wilson(U2, M, mu, alpha)
    Dl = D2 - D
    T = np.where(abs(Dl).sum(0) + abs(Dl).sum(1) > 0)[0]
    where = {int(i % L.n) // per for i in T}
    I, J = rng.choice(4 * L.n, 3, replace=False), rng.choice(4 * L.n, 3, replace=False)
    s1, l1 = np.linalg.slogdet(D)
    s2, l2 = np.linalg.slogdet(D2)
    left = s2 / s1 * np.exp(l2 - l1) * np.linalg.det(np.linalg.inv(D2)[np.ix_(I, J)])
    d = Dl[np.ix_(T, T)]
    right = np.linalg.det(np.block([[np.eye(len(T)) + d @ R[np.ix_(T, T)], d @ R[np.ix_(T, J)]], [R[np.ix_(I, T)], R[np.ix_(I, J)]]]))
    e1 = abs(left / right - 1)
    # equations of motion in slices 1 and 2: rows and columns of D R = 1 = R D
    u = lambda s: np.concatenate([np.arange(per) + s * per + a * L.n for a in (0, 1)])
    v = lambda s: np.concatenate([np.arange(per) + s * per + a * L.n for a in (2, 3)])
    one, err = np.eye(4 * L.n), 0.0
    for s in (1, 2):
        B, C = D[np.ix_(u(s), u(s))], D[np.ix_(u(s), v(s))]
        Cs = dg(C)
        r, c = lambda i: R[i], lambda i: R[:, i]
        err = max(err, abs(B @ r(u(s)) + C @ r(v(s)) - r(u(s - 1)) - one[u(s)]).max(), abs(-Cs @ r(u(s)) + B @ r(v(s)) - r(v(s + 1)) - one[v(s)]).max(),
                  abs(c(u(s)) @ B - c(v(s)) @ Cs - c(u(s + 1)) - one[:, u(s)]).max(), abs(c(u(s)) @ C + c(v(s)) @ B - c(v(s - 1)) - one[:, v(s)]).max())
    good = e1 < 1e-8 and err < 1e-10 and where == {2}
    ok &= good
    print("M = %.1f, mu = %.2f: formula (5.2) relative error %.0e, changed labels only in slice %s; equations of motion %.0e %s" % (M, mu, e1, sorted(where), err, "" if good else "BAD"))
# Lemma 5.2: phi on a box in Z^2 with U(1) links; the equation is imposed at the interior points only
for M in (0.0, 1.3):
    row = []
    for l in (6, 10, 14):
        ph = np.exp(2j * np.pi * rng.random((2, l, l)))
        ix = lambda x, y: x * l + y
        E = []
        for x in range(1, l - 1):
            for y in range(1, l - 1):
                r = np.zeros(l * l, complex)
                r[ix(x, y)] = M
                r[ix(x + 1, y)] -= ph[0, x, y] / 2
                r[ix(x - 1, y)] -= np.conj(ph[0, x - 1, y]) / 2
                r[ix(x, y + 1)] -= ph[1, x, y] / 2
                r[ix(x, y - 1)] -= np.conj(ph[1, x, y - 1]) / 2
                E.append(r)
        dim = l * l - np.linalg.matrix_rank(np.array(E))
        bound = 2 * l + 2 * (l - 2)                      # two layers and the two faces
        ok &= dim <= bound
        row.append("L=%d: %d <= %d of %d" % (l, dim, bound, l * l))
    print("solutions of B phi = 0 in a box, M = %.1f | %s" % (M, "; ".join(row)))
print("RESULT", "ok" if ok else "FAIL")
print("memory %.0f MB" % rss(), file=sys.stderr)

"""Rings of FIXED length L = 4, 6, 8, 10 at all temperatures: the bounds of the paper hold after L -> infinity only.
Exact spectra of the even channel (sites 0..L/2, hoppings sqrt2, 1, .., 1, sqrt2). Usage: rings.py L L ...
For L = 10 only eigenvalues are computed (memory), and chi_loc is a second difference in the field. Floating point."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import chain, finish, memory
from ordered_basis import Impurity

betas = [1., 2., 4., 8., 16., 32., 64., 256.]


def from_spectra(S, H, h1, field=2e-4):
    """(chi_loc, chi_imp) for each beta from eigenvalues with and without a field on the impurity spin."""
    logZ, s2 = [], None
    for f in (0., field):
        e, m2 = [], []
        for k in S.blocks:
            B = H[0][np.ix_(k, k)].toarray()
            B[np.arange(len(k)), np.arange(len(k))] += H[1][k] - f * S.Sz[k]
            e.append(np.linalg.eigvalsh(B))
            m2.append(np.full(len(k), (S.twice[k[0]] / 2) ** 2))
            del B
        e, m2 = np.concatenate(e), np.concatenate(m2)
        p = [np.exp(-b * (e - e.min())) for b in betas]
        logZ.append([np.log(x.sum()) - b * e.min() for b, x in zip(betas, p)])
        s2 = [x @ m2 / x.sum() for x in p] if s2 is None else s2
    memory()
    bath = np.linalg.eigvalsh(h1)
    fermi = [1 / (1 + np.exp(np.clip(b * bath, -700, 700))) for b in betas]
    loc = [2 * (y - x) / b / field ** 2 for b, x, y in zip(betas, *logZ)]
    return loc, [b * (x - .5 * (f * (1 - f)).sum()) for b, x, f in zip(betas, s2, fermi)]


print("beta =", " ".join("%g" % b for b in betas))
bad = 0
for L in [int(x) for x in sys.argv[1:]]:
    n = L // 2 + 1
    t = np.ones(n - 1)
    t[0] = t[-1] = 2 ** .5
    S = None
    S = Impurity(n, "K")
    for J, ef in ((3., 0.), (3., .9), (-1., 0.)):
        H, h1, rows = S.H(t, ef, J), chain(t, ef), []
        if L < 10:
            o = S.thermal(H, h1, betas)
            rows.append(("(1+beta/2)^2 C(beta/2)", [(1 + b / 2) ** 2 * x[0] for b, x in zip(betas, o)]))
            loc, imp = [x[1] for x in o], [x[2] for x in o]
        if L in (6, 10):
            loc2, imp2 = from_spectra(S, H, h1)
            if L == 6:  # the two ways must agree
                bad += max(abs(x / y - 1) for x, y in zip(loc, loc2)) > 1e-2 or max(abs(x - y) for x, y in zip(imp, imp2)) > 1e-6
            else:
                loc, imp = loc2, imp2
        rows += [("chi_loc", loc), ("chi_imp", imp)]
        for name, r in rows:
            print("L=%2d J=%4.1f E_F=%.1f %-22s %s" % (L, J, ef, name, " ".join("%9.3f" % x for x in r)))
        if L in (6, 10) and ef == 0 and J > 0:
            bad += loc[-1] < 10 or imp[-1] < 60
finish(bad)

#!/usr/bin/env python3
"""Figure: isotope exponents between masses 1 and 2 of random crystals (program 1). usage: figure.py OUT.pdf; needs matplotlib"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from matrix import *
from pairs import PAIRS, exponent
import matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt
r = np.random.default_rng(5); one, two = [], []; e = lambda a, b: -math.log(b/a)/math.log(2)
while len(one) < 150:
    m = rand_model(r, 1, .15); q = quad(m)
    if min(q) > .02*m.W/5: one.append((e(q[0], q[1]), e(q[1], q[3])))
while len(two) < 260:
    lg = lambda a, b: float(np.exp(r.uniform(math.log(a), math.log(b)))); u = lg(.05, 1); m = modes(CROSS(lg(.05, 1.5)), SAME(lg(.4, 3)), lg(.07, .9), 1., [[u, u*r.uniform(0, 1.4)]]*1+[[0, u]], 3.); m.U[1, 0] = m.U[0, 1]
    T = tc(m, nmax=12)
    if T == 0: continue
    q = quad(m)
    if min(q) > 0: two.append((e(q[0], q[1]), e(q[1], q[3])))
print("one band: light exponent %.3f to %.3f, heavy %.3f to %.3f" % (*[f(p[i] for p in one) for i in (0, 1) for f in (min, max)],)); print("two bands: largest sum %.6f, light above 1/2 in %d of %d, all with negative heavy exponent: %s" % (max(a+b for a, b in two), sum(a > .5 for a, b in two), len(two), all(b < 0 for a, b in two if a > .5)))
fig, ax = plt.subplots(figsize=(5.2, 3.1)); x = np.array([-.25, 1.05]); ax.fill_between(x, .5-x, 1, color="#dddddd", lw=0); ax.plot(x, .5-x, "k-", lw=1); ax.axhline(0, color="k", lw=.5); ax.axvline(.5, color="k", lw=.5, ls=":")
ax.plot(*zip(*two), ".", color="#c0504d", ms=4, label="two bands"); ax.plot(*zip(*one), "o", mfc="none", color="#1f4e79", ms=3.5, mew=.7, label="one band, weak repulsion")
ax.text(.53, .3, "excluded for harmonic phonons\n(Theorem 1)", fontsize=8)
for (n, a, pa, b, pb), lab in zip([p for p in PAIRS if p[0] in ("H3S/D3S from elements 2020", "YH6/YD6 2021", "CeH9/CeD9", "LaH10/LaDx 2018")], ("H$_3$S", "YH$_6$", "YH$_9$, CeH$_9$", "LaH$_{10}$ 2018")):
    v = exponent(b/a); ax.plot([v, v], [-.6, -.53], color="#2e7d32", lw=1.4); ax.text(v+.008, -.585 if lab[0] != "L" else -.50, lab, fontsize=7, color="#2e7d32")
ax.set_xlim(-.1, 1.0); ax.set_ylim(-.6, .6); ax.set_xlabel("exponent of hydrogen, H to D, from $T_c(D)/T_c(H)$", fontsize=9); ax.set_ylabel("exponent of the heavy atom\nin the deuteride", fontsize=9); ax.tick_params(labelsize=8); ax.legend(fontsize=7.5, loc="lower left", frameon=False, bbox_to_anchor=(0, .14)); fig.tight_layout(); fig.savefig(sys.argv[1], metadata={"CreationDate": None}); print("peak MB %.0f" % peak())

"""Figure 1. Panels a, b: drawing. Panel c: growth rates from transfer_toy.py. Usage: python figure.py [output.pdf]"""
import os, sys
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import transfer_toy as T
plt.rcParams.update({"font.size": 8.5, "mathtext.fontset": "cm", "pdf.fonttype": 42})
fig, ax = plt.subplots(1, 3, figsize=(7.8, 2.6), gridspec_kw=dict(width_ratios=[1.25, 1.25, 1.1]))
G, O, B = "0.35", "#c0392b", "#1f5f8b"
def slices(a, xs, col=G, dash=False):
    for x in xs:
        for y in range(5): a.plot([x], [y], "o", ms=2.6, color=col, zorder=3)
        a.plot([x, x], [0, 4], "-", lw=1.5, color=col, zorder=2)
    for x, y in zip(xs[:-1], xs[1:]):
        for r in range(5): a.plot([x, y], [r, r], "-", lw=.6, color=col, zorder=1)
def ins(a, x, y0, sign, txt):
    a.add_patch(plt.Rectangle((x + .12, y0 - .22), .76, 1.44, fc="#f7d9d3" if sign > 0 else "#d5e4f0", ec=O if sign > 0 else B, lw=1, zorder=4))
    p, q = (x + .22, x + .78) if sign > 0 else (x + .78, x + .22)
    a.annotate("", (q, y0 + .5), (p, y0 + .5), arrowprops=dict(arrowstyle="-|>", color=O if sign > 0 else B, lw=1.4), zorder=5)
    a.text(x + .5, y0 - .62, txt, ha="center", va="top", color=O if sign > 0 else B, fontsize=7.6, bbox=dict(fc="white", ec="none", pad=.6), zorder=6)
a = ax[0]; slices(a, [0, 1, 2, 3, 4, 5]); ins(a, 2, 2, 1, r"$1+\lambda Y$"); ins(a, 4, 2, 1, r"$1+\lambda Y$"); ins(a, 0, 2, 1, r"$1+\lambda Y$")
a.text(2.5, -.75, "time (slices of links)", ha="center", va="top"); a.set_title("a   an odd factor in some steps", loc="left", fontsize=9)
a = ax[1]; slices(a, [0, 1, 2]); slices(a, [2, 3, 4], "0.6"); ins(a, 1, 2, 1, r"$1+\lambda Y$"); ins(a, 2, 2, -1, r"$1-\lambda Y$")
a.plot([2, 2], [-.4, 4.5], "--", color="k", lw=1, zorder=6); a.text(1.85, 4.25, "half of the state", ha="right"); a.text(2.15, 4.25, "mirror image", ha="left", color="0.45")
a.text(2, -.75, r"$(1-\lambda Y)(1+\lambda Y)=1-\lambda^2Y^2$", ha="center", va="top"); a.set_title("b   glued to its mirror image", loc="left", fontsize=9)
for a, lo, hi in ((ax[0], -.3, 5.3), (ax[1], -.3, 4.3)): a.set_xlim(lo, hi); a.set_ylim(-1.7, 4.8); a.axis("off")
b = T.build(2., 1., .05, np.random.default_rng(2)); lam = np.linspace(-.4, .4, 41); a = ax[2]; N = 16
od = np.array([T.growth(b, b["L"], l, N) if l else 0. for l in lam]); ev = np.array([T.growth(b, b["E"], l, N) if l else 0. for l in lam])
if ev[-1] < ev[0]: ev = ev[::-1]
a.plot(lam, .5 * np.log(1 + lam ** 2), "k--", lw=1, label=r"bound $\frac{1}{2}\log(1+\lambda^2)$"); a.plot(lam, od, "-", color=O, lw=1.6, label="odd insertion"); a.plot(lam, ev, "-", color="0.55", lw=1.2, label="even insertion")
a.axhline(0, color="0.8", lw=.6, zorder=0); a.axvline(0, color="0.8", lw=.6, zorder=0); a.set_xlabel(r"$\lambda$"); a.set_ylabel("growth rate per step", labelpad=1); a.set_ylim(-.055, .19); a.legend(frameon=False, fontsize=7.2, loc="upper center"); a.set_title("c   toy with one quark", loc="left", fontsize=9)
fig.tight_layout(w_pad=.8); fig.savefig(sys.argv[1] if len(sys.argv) > 1 else "figure1.pdf"); 
ok = bool(np.all(od <= .5 * np.log(1 + lam ** 2) + 1e-12)); s = (ev[21] - ev[19]) / (lam[21] - lam[19])
if len(sys.argv) > 2: fig.savefig(sys.argv[2], dpi=130)
print(f"odd insertion: slope at 0 {(od[21]-od[19])/(lam[21]-lam[19]):.1e}, largest rate/bound {max(od[i]/(.5*np.log(1+lam[i]**2)) for i in range(41) if i != 20):.3f}; even insertion: slope {s:.3f}")
print("RESULT ok" if ok else "RESULT FAIL")

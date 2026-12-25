"""Figure 1 from logs/floquet_matrix.log.  usage: figure.py LOG OUT.pdf"""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rows = [x.split()[1:] for x in open(sys.argv[1]) if x.startswith("  C ")]
curves = {}
for t, a, b, w, d in rows:
    curves.setdefault(float(t), []).append((float(a), float(b), float(w), float(d)))
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 10})
fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
style = {0.2: ("#1b4f72", "-"), 0.4: ("#117a65", "--"), 0.6: ("#b9770e", "-."), 0.8: ("#922b21", ":")}
for t, c in curves.items():
    col, ls = style[t]
    A = [0.0] + [x[0] for x in c]
    ax[0].plot(A, [2 * (1 - t)**0.5] + [x[1] for x in c], color=col, ls=ls, lw=1.6, label=rf"$\lambda^*={t}$")
    ax[0].plot([0], [2 * (1 - t)**0.5], "o", color=col, ms=4, clip_on=False, zorder=5)
    ax[1].plot(A[1:], [x[2] for x in c], color=col, ls=ls, lw=1.6)
ax[0].set_xlabel(r"field parameter $a=\sqrt{2}\,F\,\Omega^{-3/2}$")
ax[0].set_ylabel(r"$b=\sqrt{2}\,\Omega^{-1/2}$")
ax[0].set_xlim(0, 3)
ax[0].set_ylim(0.6, 2.75)
ax[0].legend(frameon=False, fontsize=8.5, loc="upper left", ncol=2, handlelength=2.6, columnspacing=1.0)
ax[1].set_xscale("log")
ax[1].set_yscale("log")
ax[1].set_xlim(0.1, 3)
ax[1].set_xticks([0.1, 0.3, 1, 3], ["0.1", "0.3", "1", "3"])
ax[1].minorticks_off()
ax[1].set_xlabel(r"field parameter $a$")
ax[1].set_ylabel(r"width $-\mathrm{Im}\,\lambda$")
g = [0.1, 0.45]
ax[1].plot(g, [0.25 * x * x for x in g], color="0.45", lw=1)
ax[1].text(0.15, 0.011, r"$\propto a^2$", color="0.35")
fig.tight_layout()
fig.savefig(sys.argv[2], metadata={"CreationDate": None})
print("curves:", len(curves), " points:", len(rows), " largest deviation between the two bases: %.2f" % max(float(r[4]) for r in rows))
print("smallest width %.1e" % min(float(r[3]) for r in rows))
print("RESULT ok" if len(curves) == 4 and len(rows) == 120 else "RESULT FAIL")

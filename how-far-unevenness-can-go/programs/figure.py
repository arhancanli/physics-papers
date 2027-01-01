#!/usr/bin/env python3
"""Figure: what a reading needs. Closed formulas only."""
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
plt.rcParams.update({"font.size": 8.5, "font.family": "serif"}); c = np.logspace(0, 2.3, 400); f, ax = plt.subplots(1, 3, figsize=(7.2, 2.35))
ax[0].plot(c, (1 + c)**2 / (4 * c), "k"); ax[0].plot(c, (1 + c) / (2 * c**.5), "k--"); ax[0].plot([5.828], [2], "ko", ms=4); ax[0].plot([13.93], [2], "ko", ms=4, mfc="w"); ax[0].axhline(2, color=".7", lw=.7, zorder=0)
ax[0].set(xscale="log", xlim=(1, 30), ylim=(1, 4), xlabel="largest/smallest local value $c$", title="channels read, one present"); ax[0].text(6.2, 2.9, "limit", ha="right"); ax[0].text(28, 1.06, "equal shares,\nno direction", ha="right", fontsize=7)
ax[1].plot(c, 1 / (4 * np.arctan(c**-.5)), "k"); ax[1].plot(c, c**.5 / np.pi, "k--"); ax[1].set(xscale="log", xlim=(1, 200), ylim=(0, 4), xlabel="largest/smallest local value $c$", title="longest decay length$/W$"); ax[1].text(185, .75, "isotropic\npatches", ha="right"); ax[1].text(24, 2.45, "anisotropic\npatches", ha="right")
g = np.linspace(1.05, 10, 300); ax[2].plot(g, (g + 1) / (g - 1), "k"); ax[2].set(yscale="log", ylim=(.6, 30), xlim=(1, 10), xlabel="$g=(R_aR_b)^{1/2}/R_4$, even sample", title="$c$ needed for a wrong sign")
ax[2].plot([1.425, 1.849, 2.686], [5.71, 3.36, 2.19], "ko", ms=4); ax[2].text(2.0, 6.0, "side probes\n4, 2, 1 widths apart"); ax[2].text(9.8, .72, "safe below the line", ha="right")
f.tight_layout(w_pad=.8); f.savefig("../figures/limits.pdf", metadata={"CreationDate": None})

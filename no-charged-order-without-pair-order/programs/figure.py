# figure.py IN.csv OUT.pdf : the figure of the paper from the output of ground.py figure
import sys, numpy as np, matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt
d = np.loadtxt(sys.argv[1], delimiter=","); G, eps = d[:, 4], d[:, 5]; fig, ax = plt.subplots(1, 2, figsize=(9.2, 3.9), constrained_layout=True); t = np.logspace(-9, 0, 50)
for a, sets in ((ax[0], ((G, d[:, 6], "one electron", "tab:green", "o"), (eps, d[:, 7], "singlet on a bond", "tab:blue", "s"), (eps, d[:, 8], "two up electrons", "tab:orange", "^"), (G, d[:, 9], "spin flip", "tab:purple", "v"))), (ax[1], ((eps, d[:, 10], "quartet", "tab:red", "D"),))):
    for x, y, name, col, m in sets: a.loglog(x, np.maximum(y, 1e-30), m, ms=3, alpha=.55, color=col, label=name, mec="none")
    a.set_xlabel(r"$\varepsilon$ = largest on-site pair correlation"); a.set_xlim(1e-5, 1)
ax[0].loglog(t, t**.5, "k--", lw=1, label=r"$\varepsilon^{1/2}$"); ax[0].loglog(t, t, "k-", lw=1, label=r"$\varepsilon$"); ax[1].loglog(t, t**2, "k-", lw=1, label=r"$\varepsilon^2$"); ax[1].loglog(t, t, "k:", lw=1, label=r"$\varepsilon$")
ax[0].set_ylim(1e-8, 1.5); ax[1].set_ylim(1e-11, 1.5); ax[0].set_ylabel("correlation / constant of the theorem"); ax[0].legend(fontsize=8, loc="lower right"); ax[1].legend(fontsize=8, loc="lower right"); fig.savefig(sys.argv[2], metadata={"CreationDate": None}); print("RESULT OK figure")

"""Figure: the region of temperature and attraction without pair order on the cubic lattice (half filling).  Dark: proved; light: double precision only."""
import numpy as np, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
from strong_check import Tplus
fig, ax = plt.subplots(figsize=(6.6, 3.7)); lo, hi = .02, 40.
Tw = np.geomspace(1e-3, 3.9, 200); Uc = 2*Tw*np.tanh(np.arcsinh(np.pi*Tw/12)/2)**3; tab = np.array([[1., 1.], [2.1, 1.5], [3.4, 2.], [6.6, 3.]])
lowU = np.geomspace(1e-3, 4000, 600); env = np.full(lowU.shape, 3.9); prov = np.minimum(np.minimum(3.9, np.interp(lowU, Uc, Tw)), 104/lowU)
for k, u in enumerate(lowU):
    c = [3.9, np.interp(u, Uc, Tw)] + [t for w, t in tab if u <= w] + ([Tplus(5, u, .5)] if u > 27 else []); env[k] = min(c)
ax.fill_between(lowU, prov, hi, color="#bcd8c3", lw=0); ax.fill_between(lowU, np.minimum(env, prov), prov, color="#e6f0e8", lw=0)
ax.plot(lowU, prov, color="#2f6b43", lw=1.4); ax.plot(lowU, np.minimum(env, prov), color="#2f6b43", lw=.9, ls=(0, (4, 2)))
ax.errorbar([5, 6, 8], [.2175, .300, .3325], yerr=[.0044, .005, .0065], fmt="o", ms=3.5, color="#a33b20", lw=1)
ax.annotate("simulations", (8, .33), (14, .3), fontsize=9, color="#a33b20", va="center"); ax.text(.0016, 9, "no pair order (proved)", fontsize=10, color="#2f6b43"); ax.text(.032, 1.17, "double precision only", fontsize=7.5, color="#2f6b43")
ax.text(9, 4.6, "every density interaction: 3.9", fontsize=8.5, ha="center"); ax.text(.0015, .095, "open below the lines", fontsize=9)
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(1e-3, 4000); ax.set_ylim(lo, 20); ax.set_xlabel("attraction $U/t$"); ax.set_ylabel("temperature $T/t$")
fig.tight_layout(); fig.savefig("../figure.pdf", metadata={"CreationDate": None})
print("RESULT figure: written")

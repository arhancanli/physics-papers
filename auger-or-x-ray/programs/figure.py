# Draws figure.pdf: the formula Y = theta/(theta + theta*) against Z = (theta/alpha^3)^(1/4), alpha = 1/137.036, for the six doublet terms.   usage: figure.py LOGDIR [OUTFILE]
import os, re, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
s = open(os.path.join(sys.argv[1], "a1.log")).read(); out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "figure.pdf")
v = {w: (float(a), float(b)) for w, a, b in re.findall(r"N3 w=([\d.]+) \S+ \S+ GA=(\S+) GX=(\S+)", s)}
names = [("0.666730", r"$^2\mathrm{P^e}$ (light only)", "-", "k"), ("0.604124", r"$^2\mathrm{P^o}$, lower", "--", "C0"), ("0.702058", r"$^2\mathrm{S}$, upper", "-.", "C1"), ("0.653682", r"$^2\mathrm{D}$", "-", "C3"), ("0.625444", r"$^2\mathrm{P^o}$, upper", ":", "C0"), ("0.531461", r"$^2\mathrm{S}$, lower", (0, (5, 1, 1, 1, 1, 1)), "C1")]
Z = np.linspace(4, 60, 400); th = (Z/137.036**.75)**4
fig, ax = plt.subplots(figsize=(6, 3.5))
for k, n, ls, c in names: ts = v[k][0]/v[k][1]; ax.plot(Z, th/(th+ts), ls=ls, color=c, lw=1.5, label=n); print("curve %s theta*=%.6f Y(20)=%.4f Y(40)=%.4f" % (k, ts, *(z**4/(z**4+ts*137.036**3) for z in (20, 40))))
ax.set_xlabel(r"$Z=(\theta/\alpha^3)^{1/4}$, physical $\alpha$ inserted"); ax.set_ylabel("limit formula  $Y$"); ax.set_xlim(4, 60); ax.set_ylim(0, 1.03); ax.legend(fontsize=8, frameon=False, loc="lower right"); ax.grid(alpha=.25)
top = ax.secondary_xaxis("top", functions=(lambda z: z, lambda z: z)); top.set_xticks([(t*137.036**3)**.25 for t in (.01, .1, .3, 1, 3)]); top.set_xticklabels(["0.01", "0.1", "0.3", "1", "3"]); top.set_xlabel(r"$\theta=\alpha^3Z^4$")
fig.tight_layout(); fig.savefig(out, metadata={"CreationDate": None, "Creator": None, "Producer": None}); rss(250); print("RESULT figure done")

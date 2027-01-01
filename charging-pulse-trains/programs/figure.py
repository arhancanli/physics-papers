"""usage: figure.py OUT.pdf      draws the figure (matplotlib)"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); out = sys.argv.pop(1)
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from cells import row
plt.rcParams.update({"font.size": 8.5, "font.family": "serif", "pdf.fonttype": 42})
f, (a, b) = plt.subplots(1, 2, figsize=(6.5, 2.55)); x = np.exp(np.linspace(np.log(.1), np.log(200), 500))
for N, s in ((1, "-"), (2, "--"), (10, ":")):
    u = -np.expm1(-x); t = x/2/N; L = 1/np.tanh(t)-1/t; a.semilogx(x, 100*N*N*u*u*L/((x-u)*(2*N-u*L)), s, color="#1f4e79", label="$N=%d$" % N)
a.axhline(12.231, color="#b03a2e", lw=.8); a.text(.11, 12.5, "12.231", color="#b03a2e"); a.set_ylim(0, 14); a.set_xlim(.1, 200)
a.set_xlabel(r"charging time / relaxation time, $T/\tau$"); a.set_ylabel(r"$N^2\times$ best saving (per cent)"); a.legend(frameon=False, loc="lower center"); a.set_title("(a) any shape, $N$ equal periods", fontsize=8.5)
d = np.linspace(.2, 1, 41)
for k, c, s in (("A", "#1f4e79", "-"), ("B", "#b03a2e", "--"), ("C", "#3c7a3c", "-.")): b.plot(d, [row(k, 1800., z)[3] for z in d], s, color=c, label="cell "+k)
b.axhline(0, color="k", lw=.6); b.set_xlim(.2, 1); b.set_xlabel("duty cycle $d$"); b.set_ylabel("extra heat (per cent)"); b.legend(frameon=False); b.set_title("(b) equal on-off pulses, 10 s, in 30 min", fontsize=8.5)
f.tight_layout(); f.savefig(out, metadata={"CreationDate": None}); print("drawn")

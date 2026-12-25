"""Figure 1. (a) and (b) are drawings; (c) is computed with the toy of transfer_toy.py."""
import os, sys, tempfile
os.environ.setdefault("MPLCONFIGDIR", tempfile.mkdtemp())
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Ellipse, Rectangle
from transfer_toy import Model

plt.rcParams.update({"font.size": 8.5, "font.family": "serif", "mathtext.fontset": "cm", "axes.linewidth": 0.7})
fig, ax = plt.subplots(1, 3, figsize=(7.6, 2.55), gridspec_kw={"width_ratios": [1.15, 1.1, 1]})
blue, red, grey = "#2b5c8a", "#b5382a", "#777777"
a = ax[0]
a.set_xlim(-3.3, 5.1), a.set_ylim(-2.15, 2.0), a.axis("off")
a.plot([-3.2, 4.2], [1, 1], color=grey, lw=0.8), a.plot([-3.2, 4.2], [-1, -1], color=grey, lw=0.8)
for s in range(-2, 4):
    hot = s in (0, 1)
    a.add_patch(Ellipse((s, 0), 0.42, 2, fill=False, ec=blue if hot else grey, lw=1.6 if hot else 0.7))
    a.text(s, -1.36, "$%d$" % s, ha="center", color=blue if hot else grey)
a.plot([0.5, 0.5], [-1.2, 1.45], "--", color=red, lw=1.2)
a.text(0.5, 1.55, r"mirror $s\mapsto1-s$", ha="center", color=red)
a.annotate("", (4.3, -1.62), (2.6, -1.62), arrowprops=dict(arrowstyle="->", lw=0.8, color="k"))
a.text(2.5, -1.68, r"space axis $s$", ha="right", va="center")
a.annotate("", (3.42, 0.62), (3.42, -0.62), arrowprops=dict(arrowstyle="->", lw=0.8, color="k", connectionstyle="arc3,rad=0.25"))
a.text(3.95, 0.0, "time\n$N_t$", ha="left", va="center", fontsize=7.5)
a.set_title("(a)", loc="left", fontsize=9)
b = ax[1]
b.add_patch(Rectangle((-12, 0), 16, 1.0, color="#cfe0ef", lw=0))
b.plot([-12, -8], [0, 0], color=blue, lw=2.5, solid_capstyle="butt"), b.plot([0, 4], [0, 0], color=blue, lw=2.5, solid_capstyle="butt")
b.plot([-8, 0], [0, 0], color=red, lw=3.5, clip_on=False, solid_capstyle="butt")
b.plot([-4], [0], "o", color="k", ms=4, clip_on=False, zorder=5)
b.set_xlim(-12, 4), b.set_ylim(0, 1.0), b.set_xticks([-8, -4, 0]), b.set_yticks([0])
b.set_xlabel(r"bare mass $m_0$"), b.set_ylabel(r"twisted mass $\mu$", labelpad=1)
b.text(-4, 0.62, "Theorem 1.1:\ngluonic observables\nsymmetric in every\nperiodic state", ha="center", va="center", color=blue)
b.text(-4, 0.14, "source zero: open", ha="center", va="center", color=red)
b.set_title("(b) two Wilson flavours", loc="left", fontsize=9)
c = ax[2]
x = np.linspace(0, 1.6, 9)
f = lambda z: [dict(m=0.3, a=np.pi + z), dict(m=0.3, a=np.pi - z)]
real = [Model(2, 2, 0.7, f(-1j * v)).quotients((2,))[0] for v in x]
imag = [Model(2, 2, 0.7, f(v)).quotients((2,))[0] for v in x]
c.plot(x, real, "s-", color=red, ms=3.5, lw=1.1, label="real isospin"), c.plot(x, imag, "o-", color=blue, ms=3.5, lw=1.1, label="imaginary")
c.set_xlabel(r"chemical potential $/\,T$"), c.set_title("(c) norm quotient, toy", loc="left", fontsize=9)
c.legend(frameon=False, fontsize=7.5, loc="upper left"), c.set_ylim(0.99, max(real) * 1.012)
for q in (b, c):
    q.spines[["top", "right"]].set_visible(False)
fig.tight_layout(pad=0.4, w_pad=1.0)
fig.savefig(sys.argv[1] if len(sys.argv) > 1 else "figure1.pdf", metadata={"CreationDate": None})
good = max(abs(np.array(imag) - 1)) < 1e-10 and all(np.diff(real) > 0)
print("quotient for real isospin:", " ".join("%.4f" % v for v in real))
print("quotient for imaginary isospin minus 1: at most %.0e" % max(abs(np.array(imag) - 1)))
print("RESULT", "ok" if good else "FAIL")

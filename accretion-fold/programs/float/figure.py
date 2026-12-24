"""Figures of the paper (needs matplotlib).  usage: python3 figure.py FOLDER_WITH_CELLS OUTPUT_FOLDER"""
import importlib.util
import os
import sys

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

cells, out = sys.argv[1], sys.argv[2]
plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm", "axes.linewidth": 0.6})


def read(rate):
    rows = [line.split() for line in open(os.path.join(cells, f"cells_{rate}.txt"))]
    kind = np.array([w[2] for w in rows])
    a = np.array([[float(z) for z in w[:2] + w[3:]] for w in rows])
    return kind, a


fig, ax = plt.subplots(1, 2, figsize=(7.0, 3.1))
for rate, colour in (("2", "#1b4f72"), ("1.5", "#2874a6"), ("1", "#b03a2e"), ("0.3", "#7d6608")):
    kind, a = read(rate)
    r = 15 * (a[:, 0] + a[:, 1])
    ok = a[:, 3] > 0.4
    ax[0].fill_between(r[ok], np.maximum(a[ok, 2], 0.3), a[ok, 3], color=colour, lw=0.8)
    f = kind == "F"
    top = np.argmax(a[:, 3])
    ax[0].plot(r[top], a[top, 3], "o", ms=3.5, mfc="white", mec=colour)
    ax[0].text(r[-1] * 1.05, a[-1, 3], rf"$\dot M={rate}$", color=colour, ha="left", va="center")
ax[0].set_xscale("log")
ax[0].set_yscale("log")
ax[0].set_ylim(0.5, 170)
ax[0].set_xlim(30, 420)
ax[0].set_xticks([30, 50, 100, 200, 400])
ax[0].set_xticklabels(["30", "50", "100", "200", "400"])
ax[0].minorticks_off()
ax[0].set_xlabel(r"shock radius $r_s$ (km)")
ax[0].set_ylabel(r"luminosity $L$ ($10^{52}$ erg/s)")
ax[0].text(0.03, 0.95, "(a)", transform=ax[0].transAxes, va="top")

# (b): the two flows at rate 1 and L = 27
spec = importlib.util.spec_from_file_location("model", os.path.join(os.path.dirname(os.path.abspath(__file__)), "flow.py"))
flow = importlib.util.module_from_spec(spec)
spec.loader.exec_module(flow)
for lo, hi, style in ((1.4, 2.0, "-"), (2.1, 3.0, "--")):
    q = flow.radius(1.0, 27.0, lo, hi)
    r, u, c = flow.profile(1.0, 27.0, q)
    ax[1].plot(r / 1e5, u / 1e9, style, color="#b03a2e", lw=1.1)
    ax[1].plot(r / 1e5, c / 1e9, style, color="#1b4f72", lw=1.1)
    ax[1].plot([r[0] / 1e5] * 2, [u[0] / 1e9, flow.free_fall(r[0]) / 1e9], style, color="grey", lw=0.8)
    print("L = 27, rate 1: shock radius %.2f km" % (30 * q))
r = np.linspace(40, 100, 100)
ax[1].plot(r, flow.free_fall(r * 1e5) / 1e9, ":", color="black", lw=1)
ax[1].text(60, 8.9, "free fall", ha="left")
ax[1].text(33, 5.0, "speed of sound", color="#1b4f72")
ax[1].text(33, 0.35, "inflow speed", color="#b03a2e")
ax[1].set_xlim(30, 100)
ax[1].set_ylim(0, 11)
ax[1].set_xlabel(r"radius $r$ (km)")
ax[1].set_ylabel(r"speed ($10^9$ cm/s)")
ax[1].text(0.95, 0.95, "(b)", transform=ax[1].transAxes, va="top", ha="right")
fig.tight_layout(w_pad=2)
fig.savefig(os.path.join(out, "curve.pdf"), metadata={"CreationDate": None})

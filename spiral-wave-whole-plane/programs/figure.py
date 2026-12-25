"""Figure 1 of the paper, from the approximate solution of program two (floating point; not a part of the proof).
usage: python3 figure.py SER.npz SOL.npz figure1.pdf     (files written by program2/run_all2.sh)"""
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "program2"))
from fem2 import tables, zern
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
ser, sol = np.load(sys.argv[1]), np.load(sys.argv[2]); om = float(ser["omega"]); J, N = int(ser["J"]), int(ser["N"]); nodes, ag, m = sol["nodes"], sol["ag"], sol["m"]; nb = sol["b"].shape[1]; eta = np.diff(nodes)/2
phi = np.r_[0, np.cumsum(eta*(ag[1:]+ag[:-1]))]; a = ser["a"][:, 0]; MU = m[-1]
pser = lambda r: a[0]*r+a[1]*np.log(r)-sum(a[j]*r**(1.-j)/(j-1) for j in range(2, J+1))
def modes(r):                                             # Fourier coefficients in theta of u at the radius r
    if r <= 1: return np.array([sol["d"][i, :n]@zern(mm, n, np.array([max(r*r, 1e-12)]))[0][:, 0] if n else 0 for i, (mm, n) in enumerate(zip(m, sol["nj"]))])
    if r < nodes[-1]:
        j = min(np.searchsorted(nodes, r, side="right")-1, len(eta)-1); x = (r-nodes[j])/eta[j]-1; e = eta[j]; C = np.concatenate([sol["y"][j]*np.array([[1], [e]]), sol["b"][j], sol["y"][j+1]*np.array([[1], [e]])])
        return (tables(np.array([x]), nb)[0]@C)[0]*np.exp(1j*m*(phi[j]+e*(ag[j]*(1+x)+(ag[j+1]-ag[j])*(1+x)**2/4)))
    q = sum(ser["Q"][j, 0]*r**-j for j in range(J+1))[N-MU:N+MU+1]; return q*np.exp(1j*m*(phi[-1]+pser(r)-pser(nodes[-1])))
th = np.linspace(0, 2*np.pi, 721); E = np.exp(1j*np.outer(m, th)); km = 1/(1-1j*om*m)
def field(rs): C = np.array([modes(r) for r in rs]); return (C@E).real, ((C*km)@E).real
r1 = np.linspace(0, 75, 700); U, V = field(r1); r2 = np.linspace(0, 8, 200); U2, V2 = field(r2)
plt.rcParams.update({"font.size": 8, "font.family": "serif"}); f, ax = plt.subplots(1, 3, figsize=(7.1, 2.45), gridspec_kw=dict(width_ratios=[1, 1, 1.25]))
def image(A, rs, L, n=520):                               # bilinear interpolation of the polar table on a square grid
    x = np.linspace(-L, L, n); xx, yy = np.meshgrid(x, x); r, t = np.hypot(xx, yy), np.mod(np.arctan2(yy, xx), 2*np.pi); i = r/(rs[1]-rs[0]); j = t/(th[1]-th[0]); i0 = np.minimum(i.astype(int), len(rs)-2); j0 = np.minimum(j.astype(int), len(th)-2); di, dj = np.minimum(i-i0, 1), j-j0
    B = (1-di)*((1-dj)*A[i0, j0]+dj*A[i0, j0+1])+di*((1-dj)*A[i0+1, j0]+dj*A[i0+1, j0+1]); return np.where(r <= L, B, np.nan)
kw = dict(origin="lower", cmap="Greys", vmin=0, vmax=1, interpolation="bilinear"); ax[0].imshow(image(U, r1, 75.), extent=(-75, 75, -75, 75), **kw); ax[0].plot(60*np.cos(th), 60*np.sin(th), "r-", lw=.9); ax[0].set_title("(a) $u$, $|x|\\leq 75$")
ax[1].imshow(image(U2, r2, 8.), extent=(-8, 8, -8, 8), **kw); g = np.linspace(-8, 8, 520); ax[1].contour(g, g, image(U2, r2, 8.), [.5], colors="b", linewidths=.8); ax[1].contour(g, g, image(V2, r2, 8.), [.35], colors="r", linewidths=.8, linestyles="--"); ax[1].set_title("(b) centre, $|x|\\leq 8$")
for q in ax[:2]: q.set_aspect("equal"); q.tick_params(length=2)
i0 = 0; ax[2].plot(r1, U[:, i0], "k-", lw=.8, label="$u$"); ax[2].plot(r1, V[:, i0], "r--", lw=.8, label="$v$"); ax[2].axvline(60, color=".6", lw=.8); ax[2].set_xlim(0, 75); ax[2].set_xlabel("$x_1$ ($x_2=0$)"); ax[2].set_ylim(-.05, 1.3); ax[2].legend(loc="upper right", fontsize=7, ncol=2, frameon=False); ax[2].set_title("(c) section")
f.tight_layout(pad=.4, w_pad=.8); f.savefig(sys.argv[3], dpi=300); f.savefig(sys.argv[3].replace(".pdf", ".png"), dpi=150)
print("largest u %.4f, smallest %.4f; crests on the section:" % (U.max(), U.min()), np.round([r1[i] for i in range(1, 699) if U[i-1, 0] < .5 <= U[i, 0]], 2))

# Draws the figure of the paper (no rigour): profile for n=0 from the nodes in program1/start_n0.txt.
# usage: make_figure.py output.pdf       prints a few numbers that are quoted in the text as numerical
import os
import sys
import numpy as np
from scipy.integrate import solve_ivp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

here = os.path.dirname(os.path.abspath(__file__))


def load(n):
    rows = open(os.path.join(here, '..', 'program1', 'start_n%d.txt' % n)).read().split('\n')
    al, c = map(float, rows[0].split()[:2])
    nodes = np.array([[float(q) for q in r.split()] for r in rows[1:] if r.strip()])

    def F(x, y):
        m, R, u, l = y
        D = l / (x * x * R * u**n)
        dl = c * ((6 - al) / 2 * x * x * R * u * u - (3 - al) * (m * m / x**2 - 5 * m * u * D))
        return [x * x * R, R * (2 * D / u - m / (x * x * u * u)), -D, dl]

    X, Y = [], []
    t = np.linspace(1e-2, nodes[0, 0], 60)
    X.append(t)
    Y.append(np.array([t**3 / 3 - t**5 / 30, 1 - t * t / 6, 1 + 0 * t, c * (6 - al) / 6 * t**3]))
    for a, b in zip(nodes[:-1], nodes[1:]):
        r = solve_ivp(F, (a[0], b[0]), a[1:], method='LSODA', rtol=1e-10, atol=1e-14, t_eval=np.linspace(a[0], b[0], 9))
        X.append(r.t)
        Y.append(r.y)
    X, Y = np.concatenate(X), np.concatenate(Y, axis=1)
    m, R, u, l = Y
    slope = X * (2 * l / (X**2 * R * u ** (n + 1)) - m / (X * u) ** 2)
    return al, c, X, R, u, slope


for n in (0, 4):
    al, c, X, R, u, slope = load(n)
    i = np.argmin(slope)
    tail = (X[-1] ** al) * R[-1]
    print('n=%d alpha %.6f: steepest slope of ln rho %.3f at x=%.1f; x^alpha R at the last node %.4f' % (n, al, slope[i], X[i], tail))
al, c, X, R, u, slope = load(0)
A = 2.95335
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
fig, ax = plt.subplots(1, 2, figsize=(6.4, 2.9))
a = ax[0]
xx = np.array([3.0, 3000.0])
a.loglog(X, R, 'k-', lw=1.4, label=r'density $R$')
a.loglog(X, u**2, 'k--', lw=1.2, label=r'temperature $u^2$')
a.loglog(xx, A * xx**-al, color='0.6', lw=0.8, label=r'$A\,x^{-\alpha}$')
a.set_xlim(0.03, 1000)
a.set_ylim(1e-7, 4)
a.set_xlabel(r'$x=r/(r_0\lambda)$')
a.legend(frameon=False, loc='lower left')
a.set_title('(a) scaling functions', fontsize=9)
b = ax[1]
r = np.logspace(-6, 1.7, 400)
b.loglog(r, A * r**-al, color='0.6', lw=0.8, label=r'$t=t_c$: $A(r/r_0)^{-\alpha}$')
Xe = np.concatenate([[1e-9], X, np.logspace(np.log10(X[-1]) + 0.01, 8, 200)])
Re = np.concatenate([[1.0], R, A * Xe[len(X) + 1:] ** -al])
for k, st in ((0, '-'), (1, '--'), (2, '-.'), (3, ':')):
    lam = 10.0**-k
    b.loglog(r, lam**-al * np.exp(np.interp(np.log(r / lam), np.log(Xe), np.log(Re))), 'k' + st, lw=1.1,
             label=r'$\lambda=%s$' % {0: '1', 1: '0.1', 2: '0.01', 3: '0.001'}[k])
b.set_xlim(3e-5, 30)
b.set_ylim(1e-3, 3e8)
b.set_xlabel(r'$r/r_0$')
b.set_title(r'(b) density $\rho(r,t)/\rho_0$ at four times', fontsize=9)
b.legend(frameon=False, fontsize=7.5)
fig.tight_layout()
fig.savefig(sys.argv[1], metadata={'CreationDate': None})

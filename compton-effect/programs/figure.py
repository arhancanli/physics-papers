"""Draws figure.pdf: hydrogen, exact S(Q,E). Left: light of 7.46 keV (K = 1) scattered by 45, 90 and 135 degrees, unshifted and shifted line. Right: shape of the shifted line against the Compton profile.
usage: figure.py OUTDIR   (writes OUTDIR/figure.pdf; the log contains the numbers that are quoted)"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(200)
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
def cont(Q, k):                          # density in E = 1/4 + k^2 (units 4 Ry), closed formula of Bethe
    K = 2*Q; q = 2*k; e = 1+q*q; ang = np.arctan2(2*q, K*K-q*q+1)
    return 4*K*K/e*2**7*e*(e+3*K*K)*np.exp(-2/q*ang)/(3*(((K+q)**2+1)*((K-q)**2+1))**3*(-np.expm1(-2*np.pi/q)))
def disc(Q, nmax=60):
    n = np.arange(2, nmax+1.); K = 2*Q; a = (n-1)**2+(n*K)**2; b = (n+1)**2+(n*K)**2; en = 1-1/n**2
    return en/4, K*K/en*2**8*n**5*(n*n-1)*(3*(n*K)**2+n*n-1)*np.exp((n-3)*np.log(a)-(n+3)*np.log(b))/3
J = lambda s: 16/(3*np.pi*(1+4*s*s)**3)
eV = 4*13.605693; w = 5.0/eV                                                  # instrument: Gaussian of standard deviation 5 eV
fig, ax = plt.subplots(1, 2, figsize=(10, 3.9)); u = np.linspace(-0.6, 6.5, 900); g = lambda z: np.exp(-z*z/(2*w*w))/(w*np.sqrt(2*np.pi))
k = np.linspace(1e-4, 4.0, 1201); dk = k[1]-k[0]
for th, c in ((45, 'C0'), (90, 'C1'), (135, 'C2')):
    Q = 2*np.sin(np.radians(th/2)); coh = (1+Q*Q)**-4; en, sn = disc(Q); c_ = cont(Q, k)*2*k*dk; y = np.array([coh*g(v)+(g(v-en)*sn).sum()+(g(v-.25-k*k)*c_).sum() for v in u])
    ax[0].plot(u*eV, y/eV, c, label=r'$\theta=%d^\circ$' % th); ax[0].axvline(Q*Q*eV, color=c, ls=':', lw=1)
    tot = coh+sn.sum()+(cont(Q, k)*2*k*dk).sum(); print('theta=%d |Q|=%.4f unshifted weight %.4f discrete lines %.4f total %.4f free shift %.2f eV' % (th, Q, coh, sn.sum(), tot, Q*Q*eV))
ax[0].set_xlabel('energy loss of the light (eV)'); ax[0].set_ylabel(r'$S(Q,E)$ per eV, smoothed over 5 eV'); ax[0].legend(); ax[0].set_xlim(-30, 340); ax[0].set_ylim(0, None); ax[0].set_title('hydrogen, light of 7.46 keV'); check(200)
s = np.linspace(-1.6, 1.6, 1601); ax[1].plot(s, J(s), 'k--', lw=2, label='Compton profile $J(s)$')
for Q, c in ((1, 'C0'), (2, 'C1'), (4, 'C2')):
    E = Q*Q+2*Q*s; ok = E > .2501; y = np.zeros_like(s); y[ok] = 2*Q*cont(Q, np.sqrt(E[ok]-.25)); ax[1].plot(s[ok], y[ok], c, lw=1, label=r'$|Q|=%d$' % Q); print('|Q|=%d max of |2|Q|S - J| on the drawn part %.4f' % (Q, np.abs(y-J(s))[ok].max()))
ax[1].set_xlabel(r'$s=(E-Q^2)/(2|Q|)$'); ax[1].set_ylabel(r'$2|Q|\,S(Q,Q^2+2|Q|s)$'); ax[1].legend(loc='upper left', fontsize=8); ax[1].set_title('shape of the shifted line'); ax[1].set_ylim(0, None)
fig.tight_layout(); fig.savefig(os.path.join(sys.argv[1] if len(sys.argv) > 1 else '.', 'figure.pdf'), metadata={'CreationDate': None}); print('RESULT figure done')

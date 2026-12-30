"""The pair function: total probability, error of the replacement by its limit, narrow filters for one fine-structure line set on the first or on the second photon."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import math, numpy as np
k = lambda w: np.exp(-(w/2)**2)/(math.sqrt(2)*math.pi); w1, w2, d1, d2 = .4, 1., 1.3, .9; I1, I2 = (.25, .6), (.8, 1.25)
a = lambda w: -1j*np.sqrt(w/2)*k(w)*d1; b = lambda w: -1j*np.sqrt(w/2)*k(w)*d2
gi = 16*math.pi**2*w1**2*abs(a(w1))**2; gm = 16*math.pi**2/3*w2**2*abs(b(w2))**2
print('widths %.6f %.6f Einstein %.6f %.6f' % (gi, gm, 4*w1**3*d1**2*(k(w1)/k(0))**2, 4/3*w2**3*d2**2*(k(w2)/k(0))**2))
def nodes(c, G, J, N=2400): p, r = math.atan((J[0]-c)/G), math.atan((J[1]-c)/G); u = p+(r-p)*(np.arange(N)+.5)/N; return c+G*np.tan(u), G/np.cos(u)**2*(r-p)/N
for g in (.2, .1, .05, .025):
    G1, G2 = g*g*gi, g*g*gm; y, wy = nodes(w2, G2/2, I2); tot = rep = 0.
    for yy, v in zip(y, wy):
        x, wx = nodes(w1+w2-yy, G1/2, I1); den = g*g/((yy-w2+.5j*G2)*(x+yy-w1-w2+.5j*G1)); A = x*yy*a(x)*b(yy)*den; B = w1*w2*a(w1)*b(w2)*den
        tot += v*np.sum(wx*abs(A)**2); rep += v*np.sum(wx*abs(A-B)**2)
    f = (4*math.pi)**2*4/3; print('pair g=%.3f probability=%.6f loss/g2=%.3f replacement/g=%.4f' % (g, tot*f, (1-tot*f)/g**2, math.sqrt(rep*f)/g))
# hydrogen: line filter of half width h around the line j; spins through coefficients a, c of 1 and 2S.L in the projections (2+2S.L)/3, (1-2S.L)/3
g3s, g2p, de = 1.966e-4, .019509, 1/64
def Lam(pp, mm, pm): return [pp*(4+K)/9+mm*(1+K)/9+2*pm*(2-K)/9 for K in (2, 1, -1)]     # K = 2-rank(rank+1)/2
for al in (.1, .05, .025, .0125, 1/137.036):
    s2, s1 = al**3*g2p, al**3*g3s; d = de*al**2; hw = .45*d
    for name in ('second', 'first'):
        # second photon: Lorentz curve of width s2 (the first photon is integrated over). First photon: width s1+s2.
        G = s2 if name == 'second' else s1+s2; e = []; parts = None
        for c, lim in ((d/2, (2/3, 5/9, 1/3)), (-d/2, (1/3, 2/9, 0))):
            x, wx = nodes(c, G/2, (c-hw, c+hw), 200000); I = lambda p, r: np.sum(wx*G/2/math.pi/((x-p+.5j*G)*(x-r-.5j*G)))
            pp, mm, pm = I(d/2, d/2).real, I(-d/2, -d/2).real, I(d/2, -d/2).real; e.append(max(abs(u-v) for u, v in zip(Lam(pp, mm, pm), lim)))
            if c > 0: parts = (1-pp, mm, abs(I(d/2, -d/2)))
        print('filter %s alpha=%.5f error/(alpha log)=%.4f %.4f own line lost=%.1e other line=%.1e cross=%.1e' % ((name, al, e[0]/(al*math.log(1/al)), e[1]/(al*math.log(1/al)))+parts))
check(120); print('RESULT a4 done')

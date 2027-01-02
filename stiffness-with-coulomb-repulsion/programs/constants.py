"""The numbers of the paper, from formulas that differ from those of the text where possible. Floating point with stated bounds of the tails."""
import numpy as np
from math import pi, sqrt, gamma, exp
from common import check, must_fail, end
# Madelung: alpha = -sum_{z != 0} (-1)^{|z|}/|z| by Ewald's splitting
from math import erfc
R = range(-6, 7)
def v(p, a=sqrt(pi)):
    s = -2 * a / sqrt(pi)
    for i in R:
        for j in R:
            for k in R:
                n = sqrt(i*i + j*j + k*k)
                if n: s += np.cos(p[0]*i + p[1]*j + p[2]*k) * erfc(a*n) / n
                q = (p[0]+2*pi*i)**2 + (p[1]+2*pi*j)**2 + (p[2]+2*pi*k)**2
                if q > 1e-12: s += 4*pi/q * exp(-q/(4*a*a))
    return s
al = -v((pi, pi, pi)); al2 = -v((pi, pi, pi), 1.5)
check("Madelung's number, two splittings", abs(al-al2) < 1e-10 and abs(al-1.747564594633) < 1e-10, '%.12f' % al)
# Watson: G0 = int 1/E_p
G0 = (sqrt(6)/(32*pi**3)) * gamma(1/24)*gamma(5/24)*gamma(7/24)*gamma(11/24) / 6
check('Watson integral', abs(6*G0-1.516386059151978) < 1e-12, 'G0 = %.9f' % G0)
# D = int (v+alpha)^2 E_p = sum over the bonds (x,x+e_j) of (V^(x)-V^(x+e_j))^2, V^(x)=1/|x|, V^(0)=alpha
def Din(Rm):
    s = 6*(al-1)**2; n = int(Rm)+1; r = np.arange(-n, n+1, dtype=float); m = np.arange(-n, n)+.5
    for a in m:                                   # midpoint (a,b,c): the bond runs along the first axis; three directions by symmetry
        b = r[:, None]**2 + r[None, :]**2; u = a*a + b
        x = (a-.5)**2+b; y = (a+.5)**2+b; w = (u < Rm*Rm) & (x > 0) & (y > 0)
        s += 3*np.sum((1/np.sqrt(x[w]) - 1/np.sqrt(y[w]))**2)
    return s
# tail: (1/|x|-1/|y|)^2 <= m_j^2/(|m|^2(|m|^2-1/4)^2) <= 1.0001 m_j^2/|m|^6 for the midpoint m; |grad(m_j^2/|m|^6)| <= 8/|m|^5; compare with the integral over unit cubes
def tail(Rm): return 1.0001*(4*pi/(Rm-1) + 3*8*.87*4*pi/(2*(Rm-5)**2))
D1, D2 = Din(60.), Din(110.); up = D2+tail(110.)
check('D from below, two radii', D1 < D2 < D1+tail(60.), 'sums %.4f, %.4f; D <= %.4f; estimate %.4f' % (D1, D2, up, D2+4*pi/110))
cost = lambda r: al*r/4 + (up*al)**.25*r**.75/(2*sqrt(2))
a = lambda r: .75 - sqrt((3.75+cost(r))*G0/2)
x, y = 0., 2.
for _ in range(60): x, y = ((x+y)/2, y) if a((x+y)/2) > 0 else (x, (x+y)/2)
check('r_1 >= 0.50', x > .50, 'zero of a(r) at %.4f' % x)
c, mu0, hbar, ec = 299792458., 1.25663706e-6, 1.054571817e-34, 1.602176634e-19
coul = 1.43996448/.4                              # e^2/(4 pi eps0 a) in eV, a = 0.4 nm
g2 = mu0*ec**2*.4e-9*(.1*ec)/hbar**2
print('e^2/(4 pi eps0 a) = %.4f eV; dielectric constant for r = 2.07: %.2f; for r = 0.50: %.1f; g^2 = %.3e' % (coul, coul/.1/2.07, coul/.1/.5, g2))
print('r      a(r)     dielectric constant')
for r in (.01, .05, .1, .2, .3, .4, .45, .5): print('%.2f  %.5f  %.0f' % (r, a(r), coul/.1/r))
must_fail('r = 0.6 in the second theorem', a(.6) < 0, 'a(0.6) = %.4f' % a(.6))
# order: m_*^2(r), lambda = 1/2, a = 9/10; J0 on midpoint grids, the error is c/n
def J0(n):
    p = (np.arange(n//2)+.5)*2*pi/n; c1 = np.cos(p); s = 0.
    for q in c1:
        g = (q + c1[:, None] + c1[None, :])/3; f = np.maximum(.5+.5*g, 0)
        s += np.sum(f*f/(8*6*(1-g)*(1+.9*g)))
    return 8*s/n**3
j1, j2, j3 = J0(64), J0(128), J0(256); J = 2*j3-j2
check('J0', abs(J-(2*j2-j1)) < 1e-6 and J < .0108779, '%.8f' % J)
eT = lambda r: 1.527885+.058431*r
low = lambda e, ec, r: .125 + .5*(e-ec)/12 - sqrt((e+ec+.45+.9*r*(e-ec)/12)*J)       # e = (T-W)/M, ec = -W/M
m2 = lambda r: .125 + .5*(eT(r)-al*r/8)/12 - sqrt((eT(r)+al*r/8+.45+.9*r*eT(r)/12)*J)   # the function of the text
print('m2:', ' '.join('%.2f:%.4f' % (r, m2(r)) for r in (0, .5, 1, 1.5, 2, 2.07)))
g = [low(eT(r)+x, al*r/8-y, r)-m2(r) for r in np.linspace(0, 2.07, 40) for x in np.linspace(0, .6, 13) for y in np.linspace(0, 1, 11)]
check('more energy or less repulsion never lowers the bound', min(g) > -1e-12)
check('m2(2.07) > 0 > m2(2.09)', m2(2.07) > 0 > m2(2.09))
r = 1.; print('r = 1: 2 m2 = %.4f; twist pi/2, L = 2.5e6, t = 0.1 eV: %.3g eV' % (2*m2(1), 2*m2(1)*(pi/2)**2*2.5e6*.1))
end()

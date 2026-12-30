"""The constants of Theorem 1 coded a second time from the text (ordinary quadrature, no upper sums): the values must lie slightly BELOW those of a3_constants.py."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np
from math import comb, pi, sqrt
from scipy.integrate import cumulative_simpson, simpson
T = 107.011; w = 2.; n = 30; Ec = 1.5; t = np.linspace(-T/2, T/2, 6001); I = lambda f: cumulative_simpson(f, x=t, initial=0)
g = [np.cos(pi*t/T)**n]+[sum(comb(n, i)*(1j*pi/T*(2*i-n))**j*np.exp(1j*pi*t/T*(2*i-n)) for i in range(n+1)).real/2**n for j in range(1, 20)]
def M2(E): k = np.sqrt(2*E); return 4/3*(2/(pi*k))*36*(2*pi/k/(1-np.exp(-2*pi/k))*(1+1/k**2)/9)*k**4/(1+k*k)**4*np.exp(-4/k*np.arctan(k))
E = np.linspace(.9, 2.1, 4001); gh = np.array([simpson(g[0]*(np.cos((e-Ec)*t)+np.cos((e-Ec+2*w)*t)), x=t) for e in E])/2
a = np.cos(pi*(E-1.5)/1.2)**10*np.sqrt(M2(E))*gh; na = sqrt(simpson(a*a, x=E)); nd = sqrt(simpson(np.gradient(a, E, edge_order=2)**2, x=E))
e = np.linspace(1e-4, 10, 40001); mass = simpson(M2(e), x=e)
u0 = np.interp(t, t[::60], [sqrt((simpson(M2(e)*np.minimum(x, 2/np.maximum(abs(e-Ec), 1e-9))**2, x=e)+(1/3-mass)*min(x, 2/(Ec+.125))**2)/4) for x in I(g[0])[::60]])
def mom(u, En, h, c):
    q = -(c*c+2*En); r = np.sqrt(np.maximum(2*u*h-q*u*u, 0)); return c*u+(r if q <= 0 else np.where(q*u >= h, h/sqrt(q) if q > 0 else 0, r))
P0 = 1/sqrt(3); J1 = [I(abs(x))/2*P0 for x in g]; h1 = lambda j: J1[j+1]+abs(g[j])/2*P0
pp = [sqrt(.6)*mom(J1[j] if j else u0, Ec, h1(j), .5) for j in range(19)]; pm = [sqrt(.6)*mom(np.minimum(J1[j], h1(j)/(w+.375)), -.5-w, h1(j), .5) for j in range(19)]
S = lambda p, m: sum(comb(m, j)*I(abs(g[m-j])*p[j])[-1] for j in range(m+1))/2; m = 18; eps = S(pp, m)*(1.4**-m+1.4**-m)+S(pm, m)*(1.4**-m+5.4**-m); tot = 0
for p, En in ((pp, 3.5), (pp, -.5), (pm, -.5), (pm, -4.5)):
    y = I(g[0]*p[0])/2; h = I(abs(g[1])*p[0]+g[0]*p[1])/2+g[0]*p[0]/2; y = np.minimum(y, h/(-.5-En)) if En < -.6 else y; tot = tot+sqrt(.7415556)*mom(y, En, h, 1.)
print('second norm_a=%.5f norm_da=%.4f eps2=%.3e c3=%.1f' % (na, nd, eps, I(g[0]*abs(np.cos(w*t))*tot)[-1])); print('RESULT a4 done, %.0f MB' % check(250))

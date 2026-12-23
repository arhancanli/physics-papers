# Floating point: (a) constants of Theorem 2.8 (T > 0), Table 4; (b) H_0 of Theorem 2.7 for two arrays (last column of Table 5) with the London estimate of version 1; (c) the constant c_alpha of Theorem 2.9.  SI units in (b).
import numpy as np
from scipy.integrate import quad
from scipy.special import ive, erf
pi = np.pi
def p3(t): z = 2*t; return (ive(0, z) if z < 1e6 else (1+1/(8*z))/np.sqrt(2*pi*z))**3
def lap(w): return sum(quad(lambda x: w(np.exp(x))*p3(np.exp(x))*np.exp(x), x, x+5, limit=200)[0] for x in range(-40, 60, 5))
s = np.linspace(1e-4, .24999, 6000); es = 1-np.sqrt(1-4*s); I3 = lap(lambda t: 1/np.sqrt(pi*t))
for u, tau in ((.1, .2), (1, .1), (1, .3), (1, .6), (4, .1)):
    r = u/2; E = lambda t: erf(tau*np.sqrt(t/r)); G = lambda t: np.sqrt(r/(pi*t))*np.exp(-tau**2*t/r)
    n1 = lap(lambda t: tau*(1+E(t))+G(t)); n2 = lap(lambda t: 2*tau*(1+E(t))+G(t)); a1 = (s/2*(1-(1+2*es)*n1)).max(); a2 = max(1-n2, 0)**2/8
    print('THERMAL U/J %g T/J %g nu %.4f nu2 %.4f a_T/J %.4f zero temperature %.4f' % (u, tau, n1, n2, max(a1, a2), (1-I3*np.sqrt(r))**2/2))
Phi0, mu0, kB = 2.067834e-15, 4e-7*pi, 1.380649e-23
for a, J, u in ((1e-6, 1., 1.), (1e-5, 24., .01)):
    inv = (Phi0/2/pi)**2/(mu0*a)/kB; g = J/inv; n = 1-I3*np.sqrt(u/2); H0 = 1/(1/pi+2*pi/(g*n*n)); unit = Phi0/2/pi/a**2; lon = g/2*np.log(1/np.sqrt(g))
    print('ARRAY a %.0e m J/kB %g K U/J %g: 1/g^2 = %.4g K, g^2J = %.2e, length/a = %.3g, H_0 = %.2e T, London = %.2e T, ratio %.1f' % (a, J, u, inv, g, g**-.5, H0*unit, lon*unit, lon/H0))
for a in (.1, .15, .2, .24):
    print('INSULATOR a %g constant %.4g' % (a, sum(n**4*(4*a)**n for n in range(4, 20000, 2))/1024))
print('RESULT sizes done')

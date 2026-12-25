# Second-order perturbation theory (floating point): sum over the states of hydrogen, dipole matrix elements, recoil k^2/2,
# photons alpha^2 <= k <= Lam. Prints Bethe logarithms and (E_2s - E_2p)/alpha^5 for small alpha, and compares the slope in log(1/alpha) with 1/(3 pi).
# Option --control: the polarisation sum 2/3 is replaced by 1 (photon polarisations not transversal). The comparison must then FAIL.
import numpy as np, sys
from scipy.linalg import eigh_tridiagonal
control = "--control" in sys.argv
pol = 1.0 if control else 2/3
h = 0.005
q = h*np.arange(1, int(12.2/h)); r = q**2            # grid in q = sqrt(r); radial function u = sqrt(2q) y
def levels(l):
    d = (1/h**2 + 0.375/q**2 + 2*l*(l+1)/q**2 - 4)/(4*q**2); o = -0.5/h**2/(4*q[:-1]*q[1:])
    return eigh_tridiagonal(d, o)
ev = {l: levels(l) for l in (0, 1, 2)}
E2s, z2s = ev[0][0][1], ev[0][1][:, 1]
E2p, z2p = ev[1][0][0], ev[1][1][:, 0]
def chan(E0, z0, l, fac):                             # length form below w = 5, acceleration form above
    e, Z = ev[l]; R = (Z*(r*z0)[:, None]).sum(0); w = e-E0; A = (Z*(z0/r**2)[:, None]).sum(0)
    return w, fac*np.where(w < 5, w**2*R**2, A**2/w**2)
c2s = [chan(E2s, z2s, 1, 1.)]; c2p = [chan(E2p, z2p, 0, 1/3), chan(E2p, z2p, 2, 2/3)]
def tot(c, f): return sum((p*f(w)).sum() for w, p in c)
print("levels (atomic units)", E2s, E2p, " exact -0.125")
print("sum |p|^2       2s %.5f  2p %.5f   exact 0.25, 0.25" % (tot(c2s, lambda w: 0*w+1), tot(c2p, lambda w: 0*w+1)))
print("sum |p|^2 w     2s %.5f  2p %.7f   exact 0.25, 0" % (tot(c2s, lambda w: w), tot(c2p, lambda w: w)))
L = lambda w: w*np.log(np.abs(w)*2+1e-300)
b2s, b2p = tot(c2s, L)/0.25, tot(c2p, L)/0.25
print("Bethe logarithms 2s %.4f  2p %.4f   literature 2.8118, -0.0300" % (b2s, b2p))
t, g = np.polynomial.legendre.leggauss(400)
def J(w, al, Lam):
    a, b = np.log(al**2), np.log(Lam); u = (b-a)/2*t+(a+b)/2; k = np.exp(u); G = g*(b-a)/2*k/(1+k/2)
    return (G[None, :]/(k[None, :]+k[None, :]**2/2+al**2*w[:, None])).sum(1)
ok = abs(b2s-2.8118) < 0.005 and abs(b2p+0.0300) < 0.001
als = np.array([1e-2, 1e-3, 1e-4, 1e-5, 1e-6]); lg = np.log(1/als)
for Lam in (1., 3.):
    v = np.array([pol/np.pi*(tot(c2s, lambda w: w*J(w, a, Lam))-tot(c2p, lambda w: w*J(w, a, Lam))) for a in als])
    s = np.diff(v)/np.diff(lg)
    print("Lam %g: log(1/alpha)" % Lam, lg.round(4), "(E2s-E2p)/alpha^5", v.round(5))
    print("       slopes", s.round(5), " 1/(3 pi) =", round(1/(3*np.pi), 5), "  v - log(1/alpha)/(3 pi):", (v-lg/(3*np.pi)).round(4))
    ok = ok and abs(s[-1]-1/(3*np.pi)) < 2e-4
print("RESULT ok" if ok else "RESULT fail")

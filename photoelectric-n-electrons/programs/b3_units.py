# Units, the size of alpha that the proof of Proposition 6.1 needs, the bound state of helium inside the continuum, and the cross-section of hydrogen
# from the Corollary (exact Coulomb functions).
import math
import mpmath as mp
al, Ry, hbar = 1/137.036, 13.605693, 6.582119569e-16
print('g = alpha^(3/2) = %.3e   alpha^3 = %.3e   unit of energy 4 Ry = %.2f eV   unit of time %.3e s' % (al**1.5, al**3, 4*Ry, hbar/(4*Ry)))
for b in (0.5, 1.0, 1.4, 1.5): print('time alpha^-%.1f = %5.0f units = %5.2f fs' % (b, al**-b, al**-b*hbar/(4*Ry)*1e15))
for E in (54.4, 10.):                               # sum_n s_n = sum_n (log T_0 + n log 2)^(-3/2) must be at most c/2, c = p_0/5, T_0 = alpha^(-7/5)
    c = math.sqrt(E/(4*Ry))/5; s = lambda L: float(mp.log(2)**-1.5*mp.zeta(1.5, L/mp.log(2))); lo, hi = 1., 1e7
    for _ in range(200): mid = (lo+hi)/2; lo, hi = (mid, hi) if s(mid) > c/2 else (lo, mid)
    print('electrons of %.1f eV: the logarithmic steps need log T_0 >= %.0f, alpha <= 10^(-%.0f)' % (E, hi, hi*5/7/math.log(10)))
z = 1-84/512; print('helium, 2p^2 3P even: one product of orbitals gives E <= -%.5f < -0.5 a.u. = bottom of the continuum with L = 1 and even parity; literature -0.7105 a.u., %.1f eV above the ground state' % (z*z, (2.903724-0.7105)*2*Ry))
print('helium, energy that removes both electrons %.1f eV' % (2.903724*2*Ry))
def sigma(E):
    k = mp.sqrt(2*E); f = lambda r: mp.coulombf(1, -1/k, k*r)*mp.sqrt(2/(mp.pi*k))*2*r**2*mp.exp(-r); R = mp.quad(f, [0, 2, 5, 10, 20, 40]); w = E+mp.mpf(1)/2
    return float(4*mp.pi**2*al*w*R**2/3)*2.800285e-17
def stobbe(E):                                      # closed formula, 1930
    x = 1/mp.sqrt(2*E); w = E+mp.mpf(1)/2; return float(mp.mpf(2)**9*mp.pi**2*al/3*(mp.mpf(1)/2/w)**4*mp.exp(-4*x*mp.acot(x))/(1-mp.exp(-2*mp.pi*x)))*2.800285e-17
for E in ('0.002', '0.5', '2'): print('hydrogen, electron energy %s a.u.: cross-section %.3e cm^2 (closed formula %.3e)' % (E, sigma(mp.mpf(E)), stobbe(mp.mpf(E))))
print('RESULT b3 done')

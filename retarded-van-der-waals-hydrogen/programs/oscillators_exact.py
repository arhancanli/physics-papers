# Two charged oscillators at distance R, coupled to the photon field in the dipole approximation; the energy is known exactly.
# Test of the scheme of the paper: E(R)-2E_1 = -V_0(R) + remainder, remainder of size R^-12 min(1,c/R). Atomic units, c = 1/alpha. Floating point.
import math
import numpy as np
x, wt = np.polynomial.legendre.leggauss(400)
def quad(f, a):                                   # int_0^infinity by w = a (1+x)/(1-x)
    w = a*(1+x)/(1-x); return float(np.sum(wt*f(w)*2*a/(1-x)**2))
w0, a0 = 0.471404520791, 4.5                      # static polarisability 1/w0^2 = 9/2, as for hydrogen
A = lambda w: 1/(w0**2+w**2)
def W(w, R, c):                                   # eigenvalues of the exchange kernel: one along e_3, two across
    u = w*R/c; e = np.exp(-u)/R**3; return 2*(1+u)*e, -(1+u+u*u)*e
def energies(R, c):
    s = min(w0, c/R); parts = lambda w: ((A(w)*W(w, R, c)[0], 1), (A(w)*W(w, R, c)[1], 2))
    exact = quad(lambda w: sum(m*np.log1p(-v*v) for v, m in parts(w)), s)/(2*math.pi)
    second = -quad(lambda w: sum(m*v*v for v, m in parts(w)), s)/(2*math.pi)
    return exact, second
C6 = 3/math.pi*quad(lambda w: A(w)**2, w0); ok = abs(C6-0.75*w0*a0**2) < 1e-10
print(f'C_6 (oscillators) = {C6:.9f}, closed form 3/4 w0 a^2 = {0.75*w0*a0**2:.9f}')
print('    c        R    -E R^6/C_6   -E R^7 4pi/(23 c a^2)   (E+V_0) R^12/min(1,c/R)')
rem = []
for c in (1.0, 137.0, 1e4):
    for R in (10, 30, 100, 1e3, 1e4, 1e5, 1e6):
        e, s = energies(R, c); r = (e-s)*R**12/min(1, c/R); rem.append(abs(r)) if R <= 100 else None
        print(f'{c:7.0f} {R:9.0f} {-e*R**6/C6:12.6f} {-e*R**7*4*math.pi/(23*c*a0**2):18.6f} {r:24.3f}' + ('' if R <= 100 else '   (rounding)'))
        if R/c >= 1e3: ok &= abs(-e*R**7*4*math.pi/(23*c*a0**2)-1) < 1e-3
        if R/c <= 1e-2 and R >= 100: ok &= abs(-e*R**6/C6-1) < 1e-3
ok &= max(rem) < 2000
for R in (10., 30.):                              # c = infinity: normal modes, no photon formula
    ex = sum(m*0.5*(math.sqrt(w0**2+v/R**3)+math.sqrt(w0**2-v/R**3)-2*w0) for v, m in ((2, 1), (-1, 2)))
    f = energies(R, 1e9)[0]; ok &= abs(ex/f-1) < 1e-6; print(f'normal modes without retardation, R = {R:.0f}: {ex:.10e}, formula with c = 1e9: {f:.10e}')
print('RESULT ok' if ok else 'RESULT fail')

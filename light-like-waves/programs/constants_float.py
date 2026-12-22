"""The constants of constants_ball.py once more, in double precision and with other formulas: walk numbers from multinomial sums,
the winding term by direct summation, the budget of Section 9 on a grid of (D_*,M_0), the time filter on a grid of 6.6 million points.
This program shares no code with constants_ball.py.  It is a check, not a proof.  Exit status 0 only if all numbers agree."""
import math, sys
import numpy as np
from math import comb, exp, pi, sqrt, log, cosh, sinh, cos
bad = []
def show(name, x, rel, y):
    ok = x <= y if rel == '<=' else x >= y; bad.extend([] if ok else [name]); print("%-58s %-12.6g %s %-8g %s" % (name, x, rel, y, "ok" if ok else "FAIL"))
f = math.factorial
def c1(l): return comb(l, l//2) if l % 2 == 0 else 0
def c3(l): n = l//2; return 0 if l % 2 else sum(f(l)//(f(a)*f(b)*f(n-a-b))**2 for a in range(n+1) for b in range(n+1-a))
C3 = [c3(l) for l in range(42)]
sp = T1 = .4; T0 = .075; b1, b0 = 2*pi**2*T1, 2*pi**2*T0
def loops(s):
    e = 6*exp(-4*b1)/s+6*exp(-2*b0-2*b1)/sp
    for l1 in range(2, 42, 2):
        for l0 in range(0, 300, 2):
            if l0+l1 >= 6: e += exp(log(comb(l0+l1, l0))+log(c1(l0))+log(C3[l1])-b0*l0-b1*l1)*(((l1*l1//3)//2)**2/s+(l0*l1//2)**2/sp)
    return 4*pi**2*e
def winding(s, L=6): return 4*pi**2*L*L/(16*s)*sum(exp(log(comb(l0+l1, l0))+l0*log(2)+l1*log(6)-b0*l0-b1*l1)*(l0+l1)**2 for l1 in range(L, L+60) for l0 in range(300))
show("(4.4) at s = 1e-5", loops(1e-5), '<=', 8.6e-4); show("(4.4) at s = 1/40", loops(.025), '<=', 7.5e-4); show("winding, s = 1e-5, L = 6", winding(1e-5), '<=', 1.2e-4)
show("sum", loops(1e-5)+winding(1e-5), '<=', 1e-3)
x = np.linspace(0, 20, 2000001); show("max x(1+x)e^-x", float((x*(1+x)*np.exp(-x)).max()), '<=', .841); show("S(1/16)", .841/16*((1-.75)**-2-1), '<=', .789)
# Section 7, worst case over r = U/K <= 1/1280
def win(a, A, lam, r): return 4*16*r*(sqrt(lam/r)/(2*A)+1/(16*r*A*A))+4*a*a*16/5*cosh(a*16*sqrt(r*lam))
rs = np.geomspace(1e-9, 1/1280, 200)
show("window (1/6,7/2), lambda = 3/2", max(win(1/6, 3.5, 1.5, r) for r in rs), '<=', .9966); show("window (1/5,3), lambda = 1/50", max(win(.2, 3, .02, r) for r in rs), '<=', .9987)
show("7(ii), first coefficient", sqrt(160/79.92), '<=', 1.42); show("7(ii), second coefficient", 1/79.92, '<=', .0126)
for r, y in ((1/1280, 1.42), (1/12800, 1.03), (1/64000, 1.006)): show("7(iii), upper prefactor, U/K = 1/%d" % round(1/r), 1/sqrt(.999*(1-640*r)), '<=', y)
for r, y in ((1/1280, .98), (1/64000, .998)): show("7(iii), lower prefactor, U/K = 1/%d" % round(1/r), sqrt(1-sqrt(r)), '>=', y)
# Section 8
show("weights, A", max(8+8*cosh(1), 10+2*cosh(2)+4*cosh(1)), '<=', 24); show("weights, M", 2+2*cosh(2)+8*cosh(1), '<=', 22)
A = np.r_[0, np.geomspace(1e-3, 1e3, 1500)]; X = np.r_[np.linspace(1e-3, 40, 4000), np.geomspace(40, 1e4, 400)]; hi, lo, viol = -9, 9, 0
for a in A:
    z = a-1j*X; d = z*z+pi*pi; ok = abs(d) > 1e-6; g = (np.conj(z)*(pi*pi/2)*(1+np.exp(-z))/d).imag/X; Phi = 1-g[ok]; Y = X[ok]
    hi = max(hi, Phi.max()); lo = min(lo, Phi.min()); m = Y > pi*1.0001; viol += int((abs(Phi[m]-1) > pi*pi/(Y[m]**2-pi*pi)*(1+1e-9)).sum())
show("filter, largest Phi", hi, '<=', 1.75); show("filter, smallest Phi", lo, '>=', 0); show("filter, violations of the second bound", viol, '<=', 0)
# Section 9 for given couplings, all terms divided by D_*
def thmA(U, V, K, J, eta=.01):
    Ks = min(K, 16*V); tau = 16/Ks; u = max(U*tau, 1e-5); D = 1/(2*u); ms = 1/(U*tau)+sqrt((12*K+J)/(4*U)); M0 = ms/D; v = .5*sqrt((24*K+J)*(U+44*V))
    R1 = max(1, .5*log(300*(24*K+J)/v*(1/(4*v*tau)+1/pi))); k0 = 1/(10*R1*sqrt(90*M0)); C = 100*M0*v; c = sqrt(U*Ks)/8; Rk = 1/sqrt(90*M0)
    beta = (1.75*ms+eta)/(1-9/8*Rk**2); b = eta+.0225*D; S = (sqrt(1.75*.789+eta+b)+.5*(1+sqrt(3))*sqrt(1.8*ms)*Rk)**2
    fast = pi**2/((C*.9*Rk/v)**2-pi**2)*ms; k = k0; wt = c*tau*k; slow = 4*D/(5*(2*math.sin(k/2))**2)*sinh(wt)*c*k/(2*U)
    return dict(M0=M0, v=v, R1=R1, k0=k0, L=math.ceil(2*pi/k0), c=c, C=C, ratio=C/c, step2=(beta+b)/ms, S=S/D, fast=fast/D, slow=slow/D, left=(.4995*D-S-fast-slow)/D, Lnew=pi*C/V)
rows = [(1/1280, 1/16, 1, 1/256), (1/12800, 1/16, 1, 1/256), (1/1280, 1/16, 1, 0), (1/1280, 1, 1, 1/16), (1e-6, 1e-2, 1, 1e-4), (1e-9, 5, 1, .3)]
for i, p in enumerate(rows):
    r = thmA(*p); print("U,V,K,J = %.4g,%.4g,%.4g,%.4g: "%p+" ".join("%s=%.5g" % kv for kv in r.items()))
    show("   step 2", r['step2'], '<=', 1.8); show("   S_T/D_*", r['S'], '<=', .19); show("   high energies", r['fast'], '<=', .117); show("   low energies", r['slow'], '<=', .101); show("   window", r['left'], '>=', .08)
    if i < 2: t = ((3.55, .0034, 1450, .0017, 3565), (2.49, .0011, 1020, .0021, 2986))[i]; show("   M_0", r['M0'], '<=', t[0]); show("   c", r['c'], '>=', t[1]); show("   C", r['C'], '<=', t[2]); show("   k_0", r['k0'], '>=', t[3]); show("   L", abs(r['L']-t[4]), '<=', 0)
p0 = lambda u: .999*(1-40*u)-1.39*u
show("p_0 at U = K/1280", p0(1/80), '>=', .48); show("p_0 at U = K/12800", p0(1/800), '>=', .94); show("smallest p_0 for u_0 <= 1/80", min(p0(u) for u in np.linspace(1e-5, 1/80, 1000)), '>=', .48); show("p_0 at u_0 = 1e-5", p0(1e-5), '>=', .998)
# consistency: the exact response of the Gaussian (spin-wave) model against the bound (2.4)
w0 = 9
for u in (1/80, 1/200, 1/2000):
    for lam in np.geomspace(1e-6, 12, 60):
        w = sqrt(u*16*lam)
        for th in np.linspace(0, pi, 60): w0 = min(w0, .5*sqrt(16*lam/u)*sinh(w)/(cosh(w)-cos(th))*(u/(1-40*u)*lam+sp*(2-2*cos(th)))/lam)
show("Gaussian model, response divided by (2.4) without 0.999", w0, '>=', 1.02)
print("RESULT constants_float:", "ALL AGREE" if not bad else "FAILED "+"; ".join(bad)); sys.exit(1 if bad else 0)

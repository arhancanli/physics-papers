"""Test of the identity (4.4): V(E') = int_{t1}^{t2} e^{iE't} <u_E', 1(r<R) psi(t)> dt against (d_E Phi - t1) a - i a' + i e^{2 i Phi}/(2k^2) a, root mean square over E' in [1.2, 1.8]."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, mpmath as mp
mp.mp.dps = 15; A = lambda E: np.cos(np.pi*(E-1.5)/1.2)**10*np.exp(-(E-1.5)**2*12.5)
for R, K in ((400., 1500), (1600., 4000)):
    E = np.linspace(.9, 2.1, K+1); dE = E[1]-E[0]; Eq = E[np.searchsorted(E, np.linspace(1.2, 1.8, 41))]+dE/2; t1, t2 = .8*R/np.sqrt(4.2), 1.25*R/np.sqrt(1.8)
    def u(e):                                # u_E and its derivative at R
        k = mp.sqrt(2*e); h = mp.mpf('1e-4'); n = mp.sqrt(2/(mp.pi*k)); f = lambda r: mp.coulombf(1, -1/k, k*r); return float(n*f(R)), float(n*(8*(f(R+h)-f(R-h))-(f(R+2*h)-f(R-2*h)))/(12*h))
    U = np.array([u(e) for e in E]); W = np.array([u(e) for e in Eq]); a = A(E); V = []
    for e, (p, pd) in zip(Eq, W): x = e-E; V.append((a*(pd*U[:, 0]-p*U[:, 1])/(2*(E-e))*(np.exp(1j*x*t2)-np.exp(1j*x*t1))/(1j*x)).sum()*dE)   # radial integral = Wronskian at R
    H = lambda e: mp.mpc(mp.coulombg(1, -1/mp.sqrt(2*e), mp.sqrt(2*e)*R), mp.coulombf(1, -1/mp.sqrt(2*e), mp.sqrt(2*e)*R)); h = 1e-4
    ph = np.array([float(mp.arg(H(e))) for e in Eq]); dp = np.array([float(mp.arg(H(e+h)/H(e-h))/(2*h)) for e in Eq]); V = np.array(V)
    main = (dp-t1)*A(Eq)-1j*(A(Eq+1e-5)-A(Eq-1e-5))/2e-5; osc = 1j*np.exp(2j*ph)/(4*Eq)*A(Eq); no = lambda z: np.sqrt((abs(z)**2).mean())
    print('identity R=%g V=%.3f osc=%.5f rest=%.6f without_osc=%.5f wrong_sign=%.5f' % (R, no(V), no(osc), no(V-main-osc), no(V-main), no(V-main+osc)), flush=True)
print('RESULT a5 done, %.0f MB' % check(250))

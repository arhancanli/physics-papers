"""Weak pulse on an atom with one photon channel (levels 0, 1, 1.9 and 1, 1.6, at most two photons): Schroedinger equation in the displaced frame
against the finite-level atom of Theorem 5.   usage: a3_pulse.py"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np
s2 = np.sqrt(2); chk = lambda: check(150)
def partB(g, thetas, dw):
    lev = np.array([0., 1., 1.9, 1., 1.6]); D = np.zeros((5, 5))                   # s, s', s'', e, p'
    ds = np.array([[1., .6], [.8, .5], [.7, .9]]); D[:3, 3:] = ds; D[3:, :3] = ds.T
    w = (np.arange(int(3/dw))+.5)*dw; h = g*.35*w**1.5*np.exp(-w*w/2)*np.sqrt(dw); N = len(w); ww = w[:, None]+w[None]
    Gm = 2*np.pi*(g*.35*np.exp(-.5))**2; dl = 6*Gm
    Le = -sum((h**2*ds[s, 0]**2/(lev[s]+w-1)).sum() for s in (1, 2)); Lg = -sum((h**2*ds[0, p]**2/(lev[3+p]+w)).sum() for p in (0, 1))
    wL = 1+Le-Lg; ti, tf = -1/Gm, 4/Gm; n = int((tf-ti)/.05); dt = (tf-ti)/n
    out = []
    for th in thetas:
        drive = lambda t: th*dl*np.exp(-(dl*t)**2/2)/np.sqrt(2*np.pi)
        def rhs(t, y):
            a0, a1, a2 = y; c = 2*drive(t)*np.cos(wL*t)
            f = lambda a: c*np.tensordot(D, a, 1)
            r0 = lev*a0+D@(a1@h)+f(a0)
            q = D@a1
            r1 = (lev[:, None]+w)*a1+np.outer(D@a0, h)+s2*np.tensordot(D, a2@h, 1)+f(a1)
            sg = q[:, :, None]*h
            r2 = (lev[:, None, None]+ww)*a2+(sg+sg.transpose(0, 2, 1))/s2+f(a2)
            return [-1j*r0, -1j*r1, -1j*r2]
        def rhsF(t, y):
            c, f = y; p = np.exp(-1j*Lg*(t-ti))
            return [-1j*((1+Le)*c+h@f+drive(t)*np.exp(-1j*wL*t)*p), -1j*((Lg+w)*f+h*c)]
        def rk(F, y, t):
            ax = lambda u, k, s: [p+s*q for p, q in zip(u, k)]
            k1 = F(t, y); k2 = F(t+dt/2, ax(y, k1, dt/2)); k3 = F(t+dt/2, ax(y, k2, dt/2)); k4 = F(t+dt, ax(y, k3, dt))
            return [p+dt/6*(a+2*b+2*c+d) for p, a, b, c, d in zip(y, k1, k2, k3, k4)]
        y = [np.eye(5)[0].astype(complex), np.zeros((5, N), complex), np.zeros((5, N, N), complex)]; z = [0j, np.zeros(N, complex)]
        for i in range(n):
            t = ti+i*dt; y = rk(rhs, y, t); z = rk(rhsF, z, t)
        chk()
        a0 = y[0].copy(); a1 = y[1].copy(); a0[0] -= np.exp(-1j*Lg*(tf-ti)); a0[3] -= z[0]; a1[0] -= z[1]
        err = np.sqrt((abs(a0)**2).sum()+(abs(a1)**2).sum()+(abs(y[2])**2).sum()); P1 = (abs(y[1][0])**2).sum(); PF = (abs(z[1])**2).sum()
        nn = sum((abs(q)**2).sum() for q in y)
        print('pulse g=%.4f theta=%.1f error=%.4f ratio=%.3f full=%.5f levels=%.5f quotient=%.4f norm-1=%.0e' % (g, th, err, err/g, P1, PF, P1/PF if PF else 0, nn-1), flush=True)
partB(.4, (0., .1, .2, .4, .8), .055); partB(.2828, (0., .1, .2, .4, .8), .028)
print('RESULT a3 done, MB', round(chk()))

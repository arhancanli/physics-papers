"""Ring of three anharmonic quantum atoms (d = 1, L = 3), exact diagonalisation, no time slices, no sampling. V(eta) = eta^2/2 + (b/3) eta^3 + (g/4) eta^4, V'' >= 1 - b^2/(3g).
Tests Theorem 1 (i), (ii) lower bound, (iv) in 72 cases; prints the smallest ratios. The programs a1 and a2 share no code."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(200)
import numpy as np
n = 30; up = lo = co = dw = 9.0; sr = ed = 0.0; cases = 0
for M in (0.5, 2.0):
    for g, b in ((0.0, 0.0), (1.0, 0.0), (1.0, 1.5), (4.0, 3.0)):
        km = 1-(b*b/(3*g) if g else 0); h = 0.27/M**0.25 if g else 0.40; x = (np.arange(n)-(n-1)/2)*h; D = np.arange(n)[:, None]-np.arange(n)[None, :]
        Kin = np.where(D == 0, np.pi**2/3, 2*(-1.0)**D/np.where(D == 0, 1, D)**2)/h**2/(2*M); u, w = np.meshgrid(x, x, indexing='ij')          # sinc grid in relative coordinates
        q = [u/2**.5+w/6**.5, -u/2**.5+w/6**.5, -2*w/6**.5]; et = [q[(j+1) % 3]-q[j] for j in range(3)]
        H = np.kron(Kin, np.eye(n))+np.kron(np.eye(n), Kin)+np.diag(sum(e*e/2+b*e**3/3+g*e**4/4 for e in et).ravel()); E, v = np.linalg.eigh(H); del H; check(200)
        for T in (0.05, 0.5, 2.0):
            p = np.exp(-(E-E[0])/T); rho = (v*v)@(p/p.sum()); R = rho.reshape(n, n); ed = max(ed, R[0].sum(), R[-1].sum(), R[:, 0].sum(), R[:, -1].sum())
            Ks = (rho*(1+2*b*et[0]+3*g*et[0]**2).ravel()).sum(); cov = lambda s: 1/np.tanh(np.sqrt(3*s/M)/(2*T))/(2*M*np.sqrt(3*s/M))                # e(p) = 3 at both p != 0
            for Q in (0.7, 1.5, 3.0):
                F = [sum(np.exp(-2j*np.pi*k*j/3)*np.exp(1j*Q*q[j]) for j in range(3)).ravel() for k in range(3)]; c2 = abs((rho*F[0]).sum()/3)**2
                S = [((rho*abs(f)**2).sum()-(9*c2 if k == 0 else 0))/3 for k, f in enumerate(F)]; gm = cov(km)
                up = min(up, min(Q*Q*(c2*gm*(k > 0)+gm*(S[(k+1) % 3]+S[(k+2) % 3])/3)/S[k] for k in range(3))); lo = min(lo, min(S[1], S[2])/(Q*Q*c2*cov(Ks)))
                co = min(co, np.sqrt(c2)-np.cos(min(np.pi/2, Q*np.sqrt(2*gm/3)))); dw = min(dw, 1/(1+Q*Q*2*cov(Ks)/3)-c2); sr = max(sr, abs(sum(S)-3*(1-c2))); cases += 1
print('cases=%d upper=%.5f lower=%.5f cosdiff=%.3g dwdiff=%.3g sumrule=%.1e gridedge=%.1e MB=%.0f' % (cases, up, lo, co, dw, sr, ed, check(200)))
print('RESULT done')

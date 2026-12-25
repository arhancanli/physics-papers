# The example of the paper: a = 0.3 nm, light of 500 nm, one resonance at 100 nm, Lorentz-Lorenz index 1.5 at 500 nm, 1 mm = 3,333,333 layers, pulse of total length 1 ps.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a_slab import *
a = 0.3e-9; c = 2.99792458e8; k0 = 2*PI*a/500e-9; wr = 5*k0; M = round(1e-3/a); tau = 1e-12*c/a; ps = M*a/c*1e12
bet = (1.25/4.25)/(4*PI/3)*(wr**2-k0**2); A = lambda k: (wr**2-k*k)/bet
print('k0 a = %.6f, layers %d, alpha(0) = %.4f, 1/K(0+) = %.2e s' % (k0, M, bet/wr**2, 1/(2*PI*M*bet)*a/c))
for r0 in (0.1, 0.05, 0.016):
    d2, dn, dg, n, ngL = index_bounds(k0, r0, A(k0), 2*k0*k0/bet)
    print('r0 = %.3f a: PROVED |n_a-n| <= %.2e, |n_g-n_g(LL)| <= %.2e; phase of the formula with n at 1 mm wrong by at most %.1f rad; by at most 0.1 rad up to %.1f um, 1 rad up to %.0f um; delay with n_g(LL) %.4f ps, wrong by at most %.4f ps' % (r0, dn, dg, dn*k0*M, .1/(dn*k0)*a*1e6, 1/(dn*k0)*a*1e6, (ngL-1)*ps, dg*ps))
T = np.linspace(0, 1, 2**12, endpoint=False); g = np.zeros(T.size); g[1:] = np.exp(4-1/(T[1:]*(1-T[1:]))); G = np.fft.fft(np.concatenate([g, 0*g, 0*g, 0*g])); xi = 2*PI*np.fft.fftfreq(G.size, T[1])
nrm = lambda j: np.sqrt(np.sum(abs(xi)**(2*j)*abs(G)**2)/np.sum(abs(G)**2))
for r0 in (0.1, 0.05):
    L = Lat(r0); h = k0*2e-2
    def Qf(k): I = dict(kap=k, K0=L.K0(k, 0.), vs=[L.v(k, 0., d) for d in range(1, 7)], g=1.); return bloch(A(k), k, 0., I), A(k)-I['K0']
    ks = [k0-h, k0, k0+h]; q = [Qf(k) for k in ks]; ng = (q[2][0]-q[0][0])/(2*h); g2 = (q[2][0]-2*q[1][0]+q[0][0])/h**2; n = np.sqrt(1+4*PI/(A(k0)-4*PI/3))
    R = [np.sin((x[0]-k)/2)/np.sin((x[0]+k)/2) for x, k in zip(q, ks)]; r1 = abs(R[2]**2-R[0]**2)/(2*h); r, sg, eta, den = coef(q[1][0], k0, q[1][1], k0); w1 = .3*k0
    print('r0 = %.2f a, floating point: n_a %.6f, n %.6f, n_g %.5f, delay (n_g-1) l/c = %.4f ps, phase (n_a-n) k l = %.2f rad' % (r0, q[1][0]/k0, n, ng, (ng-1)*ps, (q[1][0]/k0-n)*k0*M))
    print('   terms of (3.15): eps_A %.2e, dispersion %.2e, r^2 term %.1e, band term (w1 = 0.3 w0, j = 4) %.1e; echo r^2 = %.4f; main amplitude %.4f' % (4*sg*eta*(1+r)/den, abs(g2)*M/(2*tau**2)*nrm(2), r1/tau*nrm(1), 3*(tau*w1)**-4*nrm(4), r*r, 1-r*r)); del L
print('RESULT ok, mem %.0f MB' % mem())

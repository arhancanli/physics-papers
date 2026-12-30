"""The formulas of the paper: Poisson formula for the revivals, height and place of the first revival, detuning, numbers for hydrogen."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import itertools, numpy as np
from math import lgamma, pi, sqrt
val = lambda n, x: print('VALUE %s %.8g' % (n, x))
def weights(m, N): k = np.arange(N); return np.exp(-m + k*np.log(m) - np.array([lgamma(j + 1.) for j in k]))
def jc(tau, m, x=0.):                                         # probability of the excited atom in the Jaynes-Cummings model, detuning x = Delta/(2 g v)
    N = int(m + 14*sqrt(m) + 25); n1 = np.arange(N) + 1.; F = n1/(n1 + x*x); p = weights(m, N); return 1 - np.concatenate([np.sin(np.outer(t, np.sqrt(n1 + x*x)))**2@(p*F) for t in np.array_split(np.atleast_1d(tau), 12)])
def SS(tau, m, ks=range(-2, 6)):
    b = tau/(4*sqrt(m)); r = 0
    for k in ks: r = r + np.exp(-2j*pi*k*m)*(1 + 2j*b)**-.5*np.exp(-(tau - 2*pi*k*sqrt(m))**2/(2*(1 + 2j*b)))
    return np.exp(2j*tau*sqrt(m))*r
def formula(tau, m, x=0., ks=range(-2, 6)): return .5 + .5*(np.exp(1j*x*x*tau/sqrt(m))*SS(tau, m, ks)).real
if __name__ == '__main__':
    h1 = .5*(1 + pi*pi)**-.25; val('height', h1)
    for m in (4, 25, 100, 400, 1600):
        tau = np.linspace(0, 2*pi*2.3*sqrt(m), 4001); val('poisson_error_%d' % m, abs(jc(tau, m) - formula(tau, m)).max()*sqrt(m)); val('poisson_error_x1_%d' % m, abs(jc(tau, m, 1.) - formula(tau, m, 1.)).max()*sqrt(m))
        y = np.concatenate([np.linspace(-pi*sqrt(m), pi*sqrt(m), 4001), np.linspace(-6/sqrt(m), 6/sqrt(m), 1201)]); tau = y + 2*pi*sqrt(m); P = jc(tau, m) - .5; i = P.argmax(); val('window_max_%d' % m, P[i]); val('window_min_%d' % m, P.min()); val('place_times_sqrtm_%d' % m, y[i]*sqrt(m))
        val('envelope_excess_%d' % m, (abs(P) - h1*np.exp(-y*y/47)).max()*sqrt(m)); val('continuous_max_%d' % m, abs(formula(tau, m, 0., [0]) - .5).max())
        tau = np.linspace(8, 2*pi*sqrt(m) - 8, 2001) if m >= 25 else np.array([]); 
        if len(tau): val('quiet_%d' % m, abs(jc(tau, m) - .5).max()); val('quiet_bound_%d' % m, np.exp(-64/22))
    al = 1/137.035999; g = al**1.5; w0 = 3/16; d = 256*sqrt(2)/243; G = 4/3*w0**3*d*d; ph = .0529177/(2*al); Lx = 2*pi/w0/sqrt(2); v = sqrt(2*pi*w0)*d*sqrt(4/(Lx**3/2)); eV = 4*13.605693
    val('side_nm', Lx*ph); val('hydrogen_v', v); val('splitting_units', 2*g*v); val('splitting_GHz', 2*g*v*eV/4.135667e-15/1e9); val('ratio_to_width', 2*g*v/(al**3*G))
    w = sorted(pi*sqrt((i/.5)**2 + j*j + k*k)/Lx for i, j, k in itertools.product(range(4), repeat=3) if (i > 0) + (j > 0) + (k > 0) >= 2); val('second_mode_over_w0', w[1]/w0); val('delta_hydrogen', min(w[1] - w[0], w[0], 1/16 - 1/36))
    print('memory %.0f MB' % rss(200)); print('RESULT done')

"""One electron, first order in the light: wave packet in time (Crank-Nicolson, Numerov mass matrix) against the stationary formula of Theorem 2.
Potential -1/r + B exp(-(r-3)^2), l = 1, source r e^{-r}, pulse exp(-t^2/(2 s^2)); the phase of the core is found from the radial equation (separate method)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, mpmath as mp
from scipy.linalg import lapack
from scipy.integrate import solve_ivp
mp.mp.dps = 15; EV = 27.211386245988
def packet(B, s, Ec, Rs, dr, dt, L, T1):
    v = lambda r: 1/r**2-1/r+B*np.exp(-(r-3)**2); n = int(round(L/dr))-1; r = dr*np.arange(1, n+1); V = v(r); A = .5j*dt
    Hd = 1/dr**2+V*10/12; Hu = -.5/dr**2+V[1:]/12; Hl = -.5/dr**2+V[:-1]/12; dl, d, du, du2, ip, _ = lapack.zgttrf(1/12+A*Hl, 10/12+A*Hd, 1/12+A*Hu)
    f = np.concatenate([[0], r*np.exp(-r), [0]]); f = (f[:-2]+10*f[1:-1]+f[2:])/12; y = np.zeros(n, complex); t = -6*s; J = np.zeros((len(Rs), 2)); ix = [int(round(R/dr))-1 for R in Rs]
    for _ in range(int(round((T1+6*s)/dt))):
        tm = t+dt/2; b = (10/12-A*Hd)*y; b[:-1] += (1/12-A*Hu)*y[1:]; b[1:] += (1/12-A*Hl)*y[:-1]; b -= 1j*dt*np.exp(-tm**2/(2*s*s)-1j*Ec*tm)*f
        z, _i = lapack.zgttrs(dl, d, du, du2, ip, b); m = (y+z)/2; y = z; t += dt
        for q, i in enumerate(ix): j = (np.conj(m[i])*(8*(m[i+1]-m[i-1])-(m[i+2]-m[i-2]))/(12*dr)).imag; J[q] += (j*dt, j*tm*dt)
    return J[:, 1]/J[:, 0]
def core(B, E, Rm=14.):                      # phase of the core and int F s, by matching to Coulomb functions at Rm
    k = np.sqrt(2*E); s = solve_ivp(lambda r, y: [y[1], 2*(1/r**2-1/r+B*np.exp(-(r-3)**2)-E)*y[0], y[0]*r*np.exp(-r)], (1e-3, Rm), [1e-6, 2e-3, 0], rtol=1e-10, atol=1e-14, method='DOP853'); y, dy, I = s.y[:, -1]
    c = lambda x: (float(mp.coulombf(1, -1/k, k*x)), float(mp.coulombg(1, -1/k, k*x))); h = 1e-3; f, g = c(Rm); p, q = c(Rm+h), c(Rm-h); fp, gp = (p[0]-q[0])/(2*h), (p[1]-q[1])/(2*h)
    a = (y*gp-dy*g)/(f*gp-fp*g); b = (f*dy-fp*y)/(f*gp-fp*g); return np.arctan2(b, a), I/np.hypot(a, b)
def terms(B, s, Ec, Rs, n):                  # mean of t_1(R,E) (flight and logarithm), of tau, of the core, with the weight of the electrons
    hw = min(4.2/s, Ec-.12); E = np.linspace(Ec-hw, Ec+hw, n+1); q = [core(B, e) for e in E]; d = np.unwrap(2*np.array([z[0] for z in q]))/2; M = np.array([z[1] for z in q])
    rho = np.exp(-(E-Ec)**2*s*s)*M*M/np.sqrt(2*E); rho /= rho.sum(); g = np.linspace(E[0], E[-1], 41); h = 1e-4; k = np.sqrt(2*E); out = []
    H = lambda R, e: mp.mpc(mp.coulombg(1, -1/mp.sqrt(2*e), mp.sqrt(2*e)*R), mp.coulombf(1, -1/mp.sqrt(2*e), mp.sqrt(2*e)*R))
    tau = np.interp(E, g, [float(mp.re(mp.digamma(2+1j/mp.sqrt(2*e))))/(2*e)**1.5 for e in g])
    for R in Rs:
        ph = np.interp(E, g, [float(mp.arg(H(R, e+h)/H(R, e-h))/(2*h))-R/np.sqrt(2*e) for e in g])   # exact Coulomb phase at R without the flight R/k
        out.append(((rho*R/k).sum(), (rho*(ph-tau)).sum(), (rho*tau).sum(), (rho*np.gradient(d, E)).sum()))
    return out
for B, s, eV, Rs, n, L, T1 in ((0., 3., 40., (30., 60.), 200, 260., 95.), (1., 4., .75*EV, (40.,), 1000, 420., 260.), (-1., 4., .75*EV, (40.,), 400, 420., 260.)):
    dt = .02 if B == 0 else .04; a = packet(B, s, eV/EV, Rs, .05, dt, L, T1); b = packet(B, s, eV/EV, Rs, .05, dt/2, L, T1)
    for R, x, y, (f, l, t, c) in zip(Rs, a, b, terms(B, s, eV/EV, Rs, n)): print('packet B=%g R=%g T=%.4f flight=%.4f log=%.4f tau=%.4f core=%.4f' % (B, R, y+(y-x)/3, f, l, t, c), flush=True)
print('RESULT a2 done, %.0f MB' % check(250))

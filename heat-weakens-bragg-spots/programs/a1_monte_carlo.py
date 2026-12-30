"""Periodic block of N = L^d anharmonic quantum atoms, one component, V(eta) = eta^2/2 + (g/4) eta^4, mass 1, n imaginary time slices: hybrid Monte Carlo.
usage: a1_monte_carlo.py d L n T Q g trajectories seed
Prints, with jackknife errors: csq = |c|^2; height = I(G)/N^2; width = full width at half maximum along an axis, divided by that of the motionless block of the same size;
foot = e(kappa) S(kappa) at the smallest kappa; up = largest S/(right side of the closed inequality); lo = smallest S/(lower bound); and the exact harmonic values (g = 0) of the same sliced model."""
import os, sys, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(200)
import numpy as np
d, L, n = map(int, sys.argv[1:4]); T, Q, g = map(float, sys.argv[4:7]); ntraj, seed = map(int, sys.argv[7:9])
eps = 1/(n*T); rng = np.random.default_rng(seed); shape = (L,)*d+(n,); sax = tuple(range(d)); ax = sax+(d,); N = L**d; k = 2*np.pi*np.arange(L)/L; zero = (0,)*d
ee = sum((2-2*np.cos(k)).reshape((1,)*i+(L,)+(1,)*(d-1-i)) for i in range(d))*np.ones((L,)*d); tt = (2-2*np.cos(2*np.pi*np.arange(n)/n))/eps
def cov(s): return sum(np.where(ee > 0, 1/np.maximum(tt[j]+eps*s*ee, 1e-300), 0) for j in range(n))/n        # equal-time covariance of the harmonic crystal with spring s, by momentum
s0 = (1+np.sqrt(1+4*g*T))/2; A = tt.reshape((1,)*d+(n,))+eps*s0*ee[..., None]; A[zero+(0,)] = 1.0              # metric of the kinetic energy (affects only the speed)
def force(q):
    f = (np.roll(q, -1, d)+np.roll(q, 1, d)-2*q)/eps
    for i in range(d): h = np.roll(q, -1, i)-q; v = h*(1+g*h*h); f += eps*(v-np.roll(v, 1, i))
    return f
def action(q):
    h = np.roll(q, -1, d)-q; s = (h*h).sum()/(2*eps)
    for i in range(d): h = np.roll(q, -1, i)-q; s += eps*(h*h/2+g*h**4/4).sum()
    return s
def filt(x, w): return np.fft.ifftn(np.fft.fftn(x)*w).real
q = filt(rng.standard_normal(shape), 1/np.sqrt(A)); q -= q.mean(); dt = 0.17; ns = 10; nb = 20; burn = max(200, ntraj//6); acc = 0; t0 = time.time(); np.seterr(all='ignore')
B = [dict(F=0, P=np.zeros((L,)*d), K=0., m=0) for _ in range(nb)]
for it in range(ntraj+burn):
    p = filt(rng.standard_normal(shape), np.sqrt(A)); H0 = action(q)+0.5*(p*filt(p, 1/A)).sum(); x = q; h = dt*(0.8+0.4*rng.random()); p = p+0.5*h*force(x)
    for s in range(ns): x = x+h*filt(p, 1/A); p = p+(h if s < ns-1 else 0.5*h)*force(x)
    ok = np.log(rng.random()) < H0-action(x)-0.5*(p*filt(p, 1/A)).sum(); q = x-x.mean() if ok else q
    if it < burn: dt *= 1.03 if ok else 0.90
    else:
        acc += ok; b = B[(it-burn)*nb//ntraj]; E = np.fft.fftn(np.exp(1j*Q*(q-q.mean(axis=sax, keepdims=True))), axes=sax); b['F'] += E[zero].mean(); b['P'] += (np.abs(E)**2).mean(-1); b['m'] += 1
        b['K'] += np.mean([(1+3*g*(np.roll(q, -1, i)-q)**2).mean() for i in range(d)])
    if it % 50 == 0: check(200)
def width(c2, S):                                                                 # intensity along axis 1 at real kappa: exact formula (3.3) of the paper
    row = S[(slice(None),)+(0,)*(d-1)]; f = lambda z: np.where(abs(np.sin(z/2)) < 1e-9, L*L, np.sin(L*z/2)**2/np.maximum(np.sin(z/2)**2, 1e-300))
    I = lambda kp: c2*f(np.array(kp))*L**(2*d-2)+(f(kp+k)*row).sum()*L**(d-2); a, b = 0.0, 2*np.pi/L; h = I(0.0)/2
    for _ in range(60): m = (a+b)/2; a, b = (m, b) if I(m) > h else (a, m)
    return 2*a*L
W0 = width(1.0, np.zeros((L,)*d))
def quant(sel):
    m = sum(b['m'] for b in sel); c2 = abs(sum(b['F'] for b in sel)/m/N)**2; S = sum(b['P'] for b in sel)/m/N; K = sum(b['K'] for b in sel)/m; S[zero] -= N*c2; nz = ee > 0; gm = cov(1.0)
    up = Q*Q*(c2*gm+np.fft.fftn(np.fft.ifftn(gm).real*np.fft.ifftn(S)).real); k1 = (1,)+(0,)*(d-1)
    return np.array([c2, c2+S[zero]/N, width(c2, S)/W0, (ee*S)[k1], (S/up).max(), (S[nz]/(Q*Q*c2*cov(K)[nz])).min(), K])
full = quant(B); jk = np.array([quant(B[:i]+B[i+1:]) for i in range(nb)]); err = np.sqrt((nb-1)/nb*((jk-jk.mean(0))**2).sum(0))
G = np.fft.ifftn(cov(1.0)).real; hc2 = np.exp(-Q*Q*G[zero]); hS = np.fft.fftn(np.exp(Q*Q*(G-G[zero]))-hc2).real; sig = np.sqrt(G[zero])
print('d=%d L=%d n=%d T=%g Q=%g g=%g acceptance=%.2f seconds=%.0f MB=%.0f motionless width times L=%.4f' % (d, L, n, T, Q, g, acc/ntraj, time.time()-t0, check(200), W0))
print(' '.join('%s=%.6g+-%.2g' % (a, x, y) for a, x, y in zip(('csq', 'height', 'width', 'foot', 'up', 'lo', 'K'), full, err)))
print('cosbound=%.6g harmonic: csq=%.6g height=%.6g width=%.6g foot=%.6g' % (np.cos(min(Q*sig, np.pi/2))**2, hc2, hc2+hS[zero]/N, width(hc2, hS)/W0, (ee*hS)[(1,)+(0,)*(d-1)]))
print('RESULT', 'done' if acc > 0.3*ntraj else 'INVALID: acceptance')

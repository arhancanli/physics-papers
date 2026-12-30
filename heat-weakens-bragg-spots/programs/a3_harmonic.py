"""Periodic block with harmonic forces (spring 1, mass 1, Q = 1.5), exact sums: |c|^2, height I(G)/N^2 and full width at half maximum times L in d = 3, 2, 1. Motionless block: 5.566 for large L."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(250)
import numpy as np
Q = 1.5
def block(d, L, T):
    k = 2*np.pi*np.arange(L)/L; ee = sum((2-2*np.cos(k)).reshape((1,)*i+(L,)+(1,)*(d-1-i)) for i in range(d))*np.ones((L,)*d); w = np.sqrt(np.maximum(ee, 1e-300)); z = (0,)*d
    g = np.where(ee > 1e-12, (1/np.tanh(np.minimum(w/(2*T), 300)) if T > 0 else 1.0)/(2*w), 0.0); G = np.fft.fftn(g).real/L**d; c2 = np.exp(-Q*Q*G[z]); row = np.exp(Q*Q*(G-G[z]))-c2
    S = np.fft.fft(row.sum(axis=tuple(range(1, d))) if d > 1 else row).real                                      # momenta along axis 1 only
    f = lambda y: np.where(abs(np.sin(y/2)) < 1e-9, L*L, np.sin(L*y/2)**2/np.maximum(np.sin(y/2)**2, 1e-300)); I = lambda kp: (c2*f(np.array(kp))*L**(2*d-2)+(f(kp+k)*S).sum()*L**(d-2))/L**(2.0*d)
    h = I(0.0); lo = 0.0; hi = lo
    while I(hi) > h/2 and hi < np.pi: hi += min(0.1, 0.5/L)
    if hi >= np.pi: return c2, h, float('nan')
    for _ in range(50): m = (lo+hi)/2; lo, hi = (m, hi) if I(m) > h/2 else (lo, m)
    return c2, h, 2*lo*L
for d, Ls in ((3, (8, 16, 32, 48)), (2, (16, 64, 256)), (1, (16, 64, 256, 1024))):
    for T in (0.0, 0.5, 1.0, 4.0):
        for L in Ls: c2, h, w = block(d, L, T); print('d=%d T=%g L=%d csq=%.5g height=%.5g widthL=%.5g' % (d, T, L, c2, h, w)); check(250)
print('RESULT done MB=%.0f' % check(250))

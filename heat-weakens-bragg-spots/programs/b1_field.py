"""Tests for the appendix (field part). Floating point; they test single lemmas and the powers of N, not the theorem.
A  current lemma: two anharmonic quantum atoms between walls, exact diagonalisation; B = sum of (a_x P_x + P_x a_x)/2, |a_x| <= 1.
B  sphere lemma: integral over the directions of |sum_x exp(-iK n'.X_x)|^2, divided by L N.
C  counting lemma: N two-level atoms in one point, largest value of |sum_x J_x psi|/(N^(1/2)|(1+excited atoms)^(1/2) psi|); control: atoms with a permanent current.
D  the bound of Theorem 4 with every constant replaced by 1, per atom, at alpha = 1/137.036; size of absorption for helium and neon (leading formula)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(200)
import numpy as np
n = 22; w1 = w2 = 9.0; cases = 0
for M in (0.5, 2.0):
    h = 0.38/M**0.25; x = (np.arange(n)-(n-1)/2)*h; D = np.arange(n)[:, None]-np.arange(n)[None, :]; o = np.where(D == 0, 1, D); I = np.eye(n); q1, q2 = np.meshgrid(x, x, indexing='ij')
    T2 = np.where(D == 0, np.pi**2/3, 2*(-1.0)**D/o**2)/h**2; D1 = np.where(D == 0, 0, (-1.0)**D/o)/h; V = lambda e: e*e/2+1.5*(np.sqrt(1+e*e)-1)
    E, v = np.linalg.eigh((np.kron(T2, I)+np.kron(I, T2))/(2*M)+np.diag((V(q1)+V(q2-q1)+V(q2)).ravel())); f = lambda b: 0.5*(b[:, None]*D1+D1*b[None, :])
    for k in (0.0, 0.5, 1.5, 3.0):
        for s in (0.0, 1.0, np.pi):
            b1, b2 = np.cos(k*x), np.cos(k*x+s); B2 = (v.T@((np.kron(f(b1), I)+np.kron(I, f(b2)))@v))**2; dE = E[:, None]-E[None, :]; check(200)
            for T in (0.05, 0.4, 2.0):
                p = np.exp(-(E-E[0])/T); p /= p.sum(); dp = p[None, :]-p[:, None]; near = abs(dE) < 1e-9
                duh = (B2*np.where(near, p[None, :]/T, dp/np.where(near, 1, dE))).sum(); com = (B2*dp*dE).sum(); sq = (B2*p[None, :]).sum()
                w1 = min(w1, M*(abs(b1).max()**2+abs(b2).max()**2)/duh); w2 = min(w2, (T*duh+0.5*np.sqrt(duh*com))/sq); cases += 1
print('A cases=%d duhamel=%.6f square=%.4f' % (cases, w1, w2))
rng = np.random.default_rng(5)
for K in (2.0, 4.0):
    for sig in (0.0, 0.3):
        out = []
        for L in (4, 6, 8, 10):
            nd = 6000 if L < 8 else 24000; z = (np.arange(nd)+0.5)/nd*2-1; ph = np.pi*(1+5**.5)*np.arange(nd); s = np.sqrt(1-z*z); dirs = np.stack([s*np.cos(ph), s*np.sin(ph), z], 1)
            X = np.stack(np.meshgrid(*[np.arange(L)*2.0]*3, indexing='ij'), -1).reshape(-1, 3)+sig*rng.standard_normal((L**3, 3)); best = 0
            for e in ([0, 0, 1], [np.pi/2/K, 0, np.sqrt(1-(np.pi/2/K)**2)], [0.6, 0.0, 0.8]):
                F = np.concatenate([np.exp(-1j*K*((dirs[c:c+300]-np.array(e))@X.T)).sum(1) for c in range(0, nd, 300)]); best = max(best, 4*np.pi*(abs(F)**2).mean())
            out.append('%.3f' % (best/L**4)); check(200)
        print('B K=%g displacement=%.1f L=4,6,8,10: %s' % (K, sig, ' '.join(out)))
def top(N, c):                                                                    # symmetric states with j excited atoms, j = 0..N; J_x = c + sigma_x
    j = np.arange(N+1.); A = np.diag(np.sqrt((j[:-1]+1)*(N-j[:-1])), 1); return np.linalg.norm((A+A.T+c*N*np.eye(N+1))/np.sqrt(1+j)[None, :], 2)/np.sqrt(N)
for c, name in ((0.0, 'C lemma'), (1.0, 'C control')): print(name+' N=1,4,16,64,256: '+' '.join('%.3f' % top(N, c) for N in (1, 4, 16, 64, 256)))
a = 1/137.036; b = lambda N, a: N**(1/6)*a**.25+N**(5/3)*a**.5+a**.5+N**3*a; print('D per atom N=1,2,3,4,6: '+' '.join('%.3f' % b(N, a) for N in (1, 2, 3, 4, 6)))
sp = lambda N, a: N**(-1/6)*a**.25+N**(4/3)*a**.5+N**(-1/3)*a**.5+N**(8/3)*a
def sol(N, t):
    u, v = 1e-30, 1.0
    for _ in range(200): m = np.sqrt(u*v); u, v = (m, v) if sp(N, m) < t else (u, m)
    return u
print('D spot N=1000 alpha for error 1, 0.1, 0.01: '+' '.join('%.2e' % sol(1000, t) for t in (1, .1, .01)))
ab = lambda Z, K: a**.5*Z**4/(2*K**3.5); print('D absorption/Thomson helium 7.46 keV %.3f neon 17.4 keV %.2f' % (ab(2, 1.0), ab(10, 17.4/7.46)))
print('RESULT done MB=%.0f' % check(200))

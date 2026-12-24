# The curve of Figure 1: R^6 V_0(R)/C_6 for hydrogen as a function of the single variable alpha R (R in Bohr radii). Floating point.
import math
import numpy as np
N, b = 12, 0.8
fac = [math.factorial(n) for n in range(60)]; I = lambda n, s: fac[n]/s**(n+1)
S = np.array([[I(4+i+j, 2*b) for j in range(N)] for i in range(N)])
H = np.array([[((2+i)*(2+j)*I(2+i+j, 2*b)-b*(4+i+j)*I(3+i+j, 2*b)+b*b*I(4+i+j, 2*b))/2+I(2+i+j, 2*b)-I(3+i+j, 2*b) for j in range(N)] for i in range(N)])
D = np.array([2*I(4+i, b+1)/math.sqrt(3) for i in range(N)])
sc = 1/np.sqrt(np.diag(S)); Li = np.linalg.inv(np.linalg.cholesky(S*np.outer(sc, sc))); ev, U = np.linalg.eigh(Li@(H*np.outer(sc, sc))@Li.T); s = U.T@Li@(D*sc)
a = lambda w: (2*s[:, None]**2*(ev[:, None]+.5)/((ev[:, None]+.5)**2+w[None]**2)).sum(0)
x, wt = np.polynomial.legendre.leggauss(600)
def f(xi):                                        # (1/pi) int a(iw)^2 P(w xi) e^(-2 w xi) dw
    h = min(1, 1/xi); w = h*(1+x)/(1-x); u = w*xi
    return float(np.sum(wt*2*h/(1-x)**2*a(w)**2*(u**4+2*u**3+5*u*u+6*u+3)*np.exp(-2*u)))/math.pi
C6 = f(1e-9); k = 23*4.5**2/(4*math.pi*C6); ok = abs(C6-6.4990267) < 1e-5
print(f'C_6 = {C6:.7f}; the two asymptotes meet at alpha R = 23 a(0)^2/(4 pi C_6) = {k:.4f}')
print('log10(alpha R)   R^6 V_0/C_6   log10      ratio to R^-7 law')
for i in range(-12, 13):
    xi = 10**(i/4); v = f(xi)/C6; ok &= 0 < v < 1.0000001
    print(f'{i/4:8.2f} {v:16.6f} {math.log10(v):11.5f} {v*xi/k:14.6f}')
ok &= abs(f(1e4)/C6*1e4/k-1) < 1e-6 and abs(f(1e-3)/C6-1) < 1e-4
print('RESULT ok' if ok else 'RESULT fail')

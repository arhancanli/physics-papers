# Floating point values of the curve for Figure 1 and Table 4 (no rigour, not used in the proof). Usage: curve.py
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, a_grid as A
def W(R): R = np.asarray(R, float); q = A.fsolve(R)[0]; return 1/R-2*q/R**2, q
def F(R, h=1e-3):
    R = np.asarray(R, float); q = W(R)[1]; d = (W(R-2*h)[1]-8*W(R-h)[1]+8*W(R+h)[1]-W(R+2*h)[1])/(12*h); return 4*q-R-2*R*d
T = np.array([.5, 1, 1.5, 1.997193, 2.5, 3, 4, 6, 8, 12, 20, 39]); w, _ = W(T); f = F(T)
for r, a, b in zip(T, w, f): print('table R %9.6f  W %.7f  W+1/2 %+.3e  W\' %+.3e  R^2 F/9 %+.4f' % (r, a, a+.5, b/r**3, b*r*r/9))
g = np.concatenate([np.arange(.8, 3, .1), np.arange(3, 6, .25), np.arange(6, 12.1, .5)]); w = W(g)[0]
print('fig1', ' '.join('(%.4g,%.5f)' % (r, a) for r, a in zip(g, w)))
g = np.concatenate([np.arange(1.2, 3, .1), np.arange(3, 6, .25), np.arange(6, 12.1, .5)]); w = W(g)[0]
for lam in (1, 1.1, 1.2): print('fig2 lam', lam, ' '.join('(%.4g,%.5f)' % (r, a+(lam-1)/r+.5) for r, a in zip(g, w)))
r = np.linspace(1.5, 40, 4000); q = W(r)[1]
for lam in (1.05, 1.1, 1.15, 1.2, 1.25, 1.3):
    y = F(r)-(lam-1)*r; z = [i for i in range(len(r)-1) if y[i]*y[i+1] < 0]; print('lam', lam, 'zeros of F', [round(float(r[i]), 2) for i in z], 'depth', [round(float(1/r[i]*lam-2*q[i]/r[i]**2+.5), 5) for i in z])
h = 1e-3; x = 1.99719332; print('R_e', x, 'W', W([x])[0][0], 'F\'(R_e)', float((F([x+h])-F([x-h]))[0]/(2*h)), 'W\'\'(R_e)', float((F([x+h])-F([x-h]))[0]/(2*h)/x**3))

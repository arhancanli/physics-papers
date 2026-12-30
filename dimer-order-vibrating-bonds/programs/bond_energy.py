"""Remark 12.1, ordinary floating point, NOT a certificate: lower bound of <B_0> - <B_1> from the order m of the moduli.
For lambda >= 0 and mu:  <x_0> - <x_1> >= mu m + lowest eigenvalue of [ lambda H + (x-y) - mu (1_{|x|>c} - 1_{|y|>c}) ],  <B_0> - <B_1> = 2 (<x_0> - <x_1>).
    bond_energy.py FILE.in identifier m [FILE.in identifier m ...]"""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
from check_float import eps0, Table
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, eigsh

def bound(line, table, m, n=96):
    t = line.split(); a1, a2, u1, u2 = map(float, t[2:6]); a, u = (a1+a2)/2, (u1+u2)/2; k = 9 if t[6] == 'XY' else 18; nu, _, _, _, c, _ = (float(z) for z in t[k:k+6])
    if k == 9: X, Y = float(t[7]), float(t[8]); E = ((X-a)**2+(Y-a)**2)/2+float(eps0(X, Y)); e = lambda x, y: eps0(x, y)
    else: C = np.array(t[6:18], float).reshape(4, 3) @ (1, nu, nu**.5); E = C.mean()+((a2-a1)/2)**2; e = lambda x, y: table(x, y, u)
    L = a+1.6; z = -L+(np.arange(n)+.5)*2*L/n; x, y = np.meshgrid(z, z, indexing='ij'); V = (x-a)**2+(y-a)**2+2*e(abs(x), abs(y))-2*E-nu
    q = 2*np.pi*np.fft.fftfreq(n, 2*L/n); kin = nu*nu/4*(q[:, None]**2+q[None]**2); s = 1.*(abs(x) > c)-1.*(abs(y) > c); start = [None]
    def low(la, mu):
        W = la*V+(x-y)-mu*s; shift = W.min(); op = LinearOperator((n*n, n*n), matvec=lambda f: (la*np.fft.ifft2(kin*np.fft.fft2(f.reshape(n, n))).real+(W-shift)*f.reshape(n, n)).ravel(), dtype=float)
        w, f = eigsh(op, k=1, which='SA', tol=1e-5, v0=start[0], ncv=24); start[0] = f[:, 0]; return w[0]+shift
    r = minimize(lambda p: -(p[1]*m+low(np.exp(p[0]), p[1])), [np.log(8.), .5], method='Nelder-Mead', options=dict(xatol=2e-2, fatol=5e-4, maxfev=70)); return a, u, nu, 2*-r.fun, np.exp(r.x[0]), r.x[1]

if __name__ == '__main__':
    guard(100); A = sys.argv[1:]
    for f, i, m in zip(A[::3], A[1::3], A[2::3]):
        L = open(f).read().split('\n'); table = None if L[0] == 'FREE' else Table(os.path.join(os.path.dirname(f), L[0])); line = next(l for l in L if l.startswith('RUN '+i+' ')); a, u, nu, b, la, mu = bound(line, table, float(m))
        print('a %.3f u %.2f nu %.5f, order m = %s: <B_0> - <B_1> >= %.3f (lambda %.2f, mu %.3f)' % (a, u, nu, m, b, la, mu), flush=True)
    print('RESULT floating point, %.0f MB' % rss())

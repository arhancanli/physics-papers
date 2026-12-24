# Consistency test (floating point): the small-alpha vector N(p,q)eta against the distorted-wave amplitude a(k) of radial_amplitude.py, which contains no expansion in alpha.
# N, projected on the s1/2 s1/2 channel, must be the limit nu -> 0 of a(k)/nu^4 (up to the sign convention of the radial functions). Memory about 200 MB.
import numpy as np, resource, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from radial_amplitude import main as radial
S = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]; I2 = np.eye(2)
s1 = lambda v: np.kron(sum(v[i]*S[i] for i in range(3)), I2); s2 = lambda v: np.kron(I2, sum(v[i]*S[i] for i in range(3)))
def M(p, q, e):                                   # closed form (7.5)
    P = p+q; P2, p2, q2 = P@P, p@p, q@q; sq = s2(q)
    return ((2*sq+s1(p)@s1(P)@sq/(e+3))/((e+1)*P2)/q2+(-(e+3)*sq+s1(p)@s1(q)@sq/(e+3))/(4*(e+1)**2)/q2
            + (2*sq/(e+1)-s2(P))/P2/p2+(-(e-1)*sq+(e+1)*s2(p))/(4*(e+1)**2)/p2)/P2
x, w = np.polynomial.legendre.leggauss(40)
def limit(k):                                     # -(2/pi^2) sqrt(p e(p) q e(q)) 2 pi x angular average of the s1/2 s1/2 component
    e = k-2; p = np.sqrt(k*k-1); q = np.sqrt(e*e-1); s = 0
    for z, c in zip(x, w):
        P1 = np.array([0, 0, p]); P2 = q*np.array([np.sqrt(1-z*z), 0, z])
        # normalised spinors: upper part a I2 for electron 1; for electron 2 (negative energy) the free wave with constant upper part a' I2 is b(chi') with chi' ~ -sigma.q^
        n1 = np.sqrt((k+1)/(2*k)); n2 = np.sqrt((e+1)/(2*e)); proj = -s2(P2/q)
        s += c*np.trace(proj.conj().T@M(P1, P2, e)).real/4*n1*n2
    return -(2/np.pi**2)*np.sqrt(p*k*q*e)*2*np.pi*s
rows = {}
for nu in (0.1, 0.05, 0.025):
    g = np.sqrt(1-nu*nu); rows[nu] = [a1/nu**4 for k, a1, a2 in radial(nu, [2*g+1.5, 2*g+2, 2*g+3, 2*g+7], n=300001)]
ok = True
for j, k in enumerate((3.5, 4., 5., 9.)):
    f = [rows[nu][j] for nu in (0.1, 0.05, 0.025)]; r1 = [2*f[1]-f[0], 2*f[2]-f[1]]; ext = (4*r1[1]-r1[0])/3; L = limit(k); ok = ok and abs(ext/L-1) < .01
    print('k=%.1f: a/nu^4 for nu=0.1, 0.05, 0.025: %.4e %.4e %.4e | extrapolated %.4e | from N %.4e' % (k, *f, ext, L))
print('RESULT %s, peak memory %.0f MB' % ('ok' if ok else 'FAIL', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

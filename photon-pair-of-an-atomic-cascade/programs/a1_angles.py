"""Opening angle: the visibility V as a sum over both cones with explicit rotations, against the closed form and against the formula printed by Freedman in 1972."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import math, numpy as np
q = lambda m: m*m*(1+m)**2+8
V = lambda m: (m*m+4*m+7)**2/(12*q(m)); W = lambda m: 3*(1+m)**2/q(m); w = lambda m: (1-m)**2*q(m)/32
def freedman(m): return (7-3*m-3*m**2-m**3)**2/(12*(8-16*m+9*m**2-2*m**4+m**6))
def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
# integer polynomials, lowest power first: (7+4m+m^2)(1-m) and (8+m^2(1+m)^2)(1-m)^2
ok = mul([7, 4, 1], [1, -1]) == [7, -3, -3, -1] and mul([8, 0, 1, 2, 1], [1, -2, 1]) == [8, -16, 9, 0, -2, 0, 1]
print('identity with F_1 (integer polynomials)', ok)
def shortest(n, z):                                       # rotation by the shortest way that carries z to n
    v = np.cross(z, n); c = z@n; K = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]]); return np.eye(3)+K+K@K/(1+c)
S = [np.eye(2), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)]
def table(chi, nm=7, nf=10):                              # mean of <p (x) q> over both cones for the amplitude P(n)P(n')
    x, g = np.polynomial.legendre.leggauss(nm); m0 = math.cos(chi); mu = (1+m0)/2+(1-m0)/2*x; T = np.zeros((4, 4), complex); fr = {1: [], -1: []}
    for s in (1, -1):
        for a in range(nm):
            for b in range(nf):
                f = 2*math.pi*b/nf; r = math.sqrt(1-mu[a]**2); fr[s].append((g[a]/2/nf, shortest(np.array([r*math.cos(f), r*math.sin(f), s*mu[a]]), np.array([0, 0, float(s)]))[:, :2]))
    for wa, A in fr[1]:
        for wb, B in fr[-1]:
            M = (A.T@B).reshape(4); T += wa*wb*np.array([[M@np.kron(p, r)@M for r in S] for p in S])
    return T.real*3/(64*math.pi**2)*(2*math.pi*(1-m0))**2
for d in (10, 30, 32, 45, 60, 72.1319, 90):
    c = math.radians(d); m = math.cos(c); T = table(c); C = T/T[0, 0]; off = abs(C-np.diag(np.diag(C))).max()
    print('angle=%g V=%.6f sum=%.6f F1=%.6f W=%.6f sumW=%.6f w=%.6e sumw=%.6e S=%.4f off=%.1e' % (d, V(m), C[3, 3], freedman(m), W(m), -C[2, 2], w(m), T[0, 0], 2*math.sqrt(2)*V(m), off))
lo, hi = 0., 1.
for _ in range(60): z = (lo+hi)/2; lo, hi = (lo, z) if V(z) > 1/math.sqrt(2) else (z, hi)
print('limit cos=%.9f degrees=%.4f' % (hi, math.degrees(math.acos(hi))))
def tilted(chi, nm=8, nf=24):                              # polariser WITHOUT lens: axis = normalised projection of e_a on the plane orthogonal to n
    x, g = np.polynomial.legendre.leggauss(nm); m0 = math.cos(chi); mu = (1+m0)/2+(1-m0)/2*x; f = 2*np.pi*(np.arange(nf)+.5)/nf
    n = np.array([[math.sqrt(1-z*z)*math.cos(p), math.sqrt(1-z*z)*math.sin(p), z] for z in mu for p in f]); G = np.repeat(g, nf)
    def E(a, b):
        o = []
        for s, t in ((1, a), (-1, b)):
            k = n*np.array([1, 1, s]); e = np.array([math.cos(t), math.sin(t), 0]); u = e-(k@e)[:, None]*k; u /= np.linalg.norm(u, axis=1)[:, None]; v = np.cross(k, u)
            o.append([np.einsum('i,ia,ib->ab', G, u, u)+z*np.einsum('i,ia,ib->ab', G, v, v) for z in (-1, 1)])
        return np.sum(o[0][0]*o[1][0])/np.sum(o[0][1]*o[1][1])
    p = math.pi; return E(0, p/8)-E(0, 3*p/8)+E(p/4, p/8)+E(p/4, 3*p/8)
print('without lens: ' + ' '.join('S(%g)=%.4f' % (d, tilted(math.radians(d))) for d in (32, 60, 72.1319)))
check(120); print('RESULT a1 done')

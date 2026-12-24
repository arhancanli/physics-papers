# Section 10: (A) width factor (16/pi) I from 16 x 16 matrices, without the closed form (7.5); (B) the same with the first-order matrix element of the
# repulsion alone (non-relativistic function with small components); (C) the energy shift by pairs (p,-p). Units m = c = hbar = 1. Floating point, estimates.
import numpy as np, resource
Z2 = np.zeros((2, 2)); S = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
A = [np.block([[Z2, s], [s, Z2]]) for s in S]; B = np.diag([1, 1, -1, -1]).astype(complex); I4 = np.eye(4); o = np.zeros(3)
ap = lambda p: sum(p[i]*A[i] for i in range(3)); en = lambda p: np.sqrt(1+p@p); Lam = lambda p, s: (I4+s*(ap(p)+B)/en(p))/2
u, d = np.eye(4)[0], np.eye(4)[1]; eta = (np.kron(u, d)-np.kron(d, u))/np.sqrt(2)
G = lambda p, q, v: np.linalg.solve(2*np.eye(16)-np.kron(ap(p)+B, I4)-np.kron(I4, ap(q)+B), v.astype(complex))
def amplitude(p, q, full):
    k = p+q; k2, p2, q2 = k@k, p@p, q@q
    if full: v = (G(k, o, eta)+G(-q, q, eta))/q2+(G(o, k, eta)+G(p, -p, eta))/p2
    else: t = -2/k2*(I4+ap(k)/2); v = np.kron(t, I4)@eta/q2+np.kron(I4, t)@eta/p2      # tail -1/T(k) of the cusp at the nucleus, spinor (1, sigma.k/2)
    return np.kron(Lam(p, 1), Lam(q, -1))@v/k2
def factor(full, n1, n2):
    x, w = np.polynomial.legendre.leggauss(n1); y, g = np.polynomial.legendre.leggauss(n2); tot = 0
    for t, c in zip((x+1)/2, w/2):
        Q = t/(1-t); ep = np.sqrt(1+Q*Q)+2; P = np.sqrt(ep*ep-1); a, b = 2*np.log(P-Q), 2*np.log(P+Q)          # variable ln|p+q|^2
        for h, f in zip((a+b)/2+(b-a)/2*y, (b-a)/2*g):
            z = (np.exp(h)-P*P-Q*Q)/(2*P*Q); q = Q*np.array([np.sqrt(max(0, 1-z*z)), 0, z])
            tot += 8*np.pi**2*Q*Q*c/(1-t)**2*P*ep*f*np.exp(h)/(2*P*Q)*np.linalg.norm(amplitude(np.array([0, 0, P]), q, full))**2
    return 16/np.pi*tot
c1, c2, c3 = factor(True, 50, 40), factor(True, 70, 60), factor(False, 70, 60)
print('width / (Z^2 psi_0(0,0)^2 alpha^10 m c^2): all terms %.5f (coarser grid %.5f); repulsion alone, first order %.3f' % (c2, c1, c3))
K = 0; x, w = np.polynomial.legendre.leggauss(200)
for t, c in zip((x+1)/2, w/2):
    P = t/(1-t); r = np.array([0, 0, P]); mm = np.kron(Lam(r, -1), Lam(-r, -1)); pm = np.eye(16)-mm-np.kron(Lam(r, 1), Lam(-r, 1))
    for X in (mm, pm): K += 8*c/(1-t)**2/P**2*np.real(np.vdot(X@eta, G(r, -r, X@eta)))
al = 1/137.035999; print('shift by pairs / (alpha^5 <delta(r12)> m c^2) = %.6f, pi/2+5/3 = %.6f' % (K, np.pi/2+5/3))
print('helium, <delta(r12)> = 0.106345: %.2e hartree; (Z alpha)^3/(6 pi) at Z = 2: %.2e; factor for the density Z^3/(8 pi): %.4f, 1/(6 pi) = %.4f' % (K*al**3*0.106345, (2*al)**3/6/np.pi, K/8/np.pi, 1/6/np.pi))
ok = abs(c2-1.460244) < 1e-5 and abs(c1-c2) < 1e-5 and abs(c3-11.5145) < 1e-2 and abs(K-np.pi/2-5/3) < 1e-6
print('RESULT %s, peak memory %.0f MB' % ('ok' if ok else 'FAIL', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

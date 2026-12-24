# ESTIMATE, not a result: formal golden-rule width of Section 10. Gamma = (16/pi) I Z^2 psi_0(0,0)^2 alpha^10 m c^2, I = int d^3p d^3q delta(e(p)-e(q)-2)|N eta|^2 (singlet).
# The angular integrand peaks at p = -q when q is large; the variable u = ln|p+q|^2 resolves the peak. Then psi_0(0,0)^2 for helium from a Hylleraas basis (floating point).
import numpy as np, resource
from math import factorial as f
from scipy.linalg import eigh
S = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]; I2 = np.eye(2)
s1 = lambda v: np.kron(sum(v[i]*S[i] for i in range(3)), I2); s2 = lambda v: np.kron(I2, sum(v[i]*S[i] for i in range(3)))
eta = np.array([0, 1, -1, 0])/np.sqrt(2)
def dens(e, z):                                   # |N eta|^2 = |M eta|^2 (e(p)+1)(e(q)+1)/(4 e(p) e(q)), M from (7.5)
    P1 = np.array([0, 0, np.sqrt((e+2)**2-1)]); q = np.sqrt(e*e-1); P2_ = q*np.array([np.sqrt(max(0, 1-z*z)), 0, z]); P = P1+P2_; P2, p2, q2 = P@P, P1@P1, q*q; sq = s2(P2_)
    M = ((2*sq+s1(P1)@s1(P)@sq/(e+3))/((e+1)*P2)/q2+(-(e+3)*sq+s1(P1)@s1(P2_)@sq/(e+3))/(4*(e+1)**2)/q2
         + (2*sq/(e+1)-s2(P))/P2/p2+(-(e-1)*sq+(e+1)*s2(P1))/(4*(e+1)**2)/p2)/P2
    return np.sum(abs(M@eta)**2)*(e+3)*(e+1)/(4*(e+2)*e)
def angle(e, nz):
    e1 = e+2; p, q = np.sqrt(e1*e1-1), np.sqrt(e*e-1); lo, hi = 2*np.log((e1*e1-e*e)/(p+q)), 2*np.log(p+q); x, w = np.polynomial.legendre.leggauss(nz)
    u = (hi+lo)/2+(hi-lo)/2*x; P2 = np.exp(u); z = np.clip((P2-p*p-q*q)/(2*p*q), -1, 1)
    return sum((hi-lo)/2*c*g/(2*p*q)*dens(e, t) for c, g, t in zip(w, P2, z))
for nq, nz in ((24, 16), (48, 24)):
    x, w = np.polynomial.legendre.leggauss(nq); tot = 0; far = {5: 0, 20: 0}
    for t, c in zip((x+1)/2, w/2):
        q = t/(1-t); e = np.sqrt(1+q*q); p = np.sqrt((e+2)**2-1); d = 8*np.pi**2*c/(1-t)**2*q*q*p*(e+2)*angle(e, nz); tot += d
        for k in far: far[k] += d*(q > k)
    coef = 16/np.pi*tot; print('quadrature %d x %d: I = %.6e, coefficient (16/pi) I = %.6f' % (nq, nz, tot, coef))
Z = 2.0
def J(a, b, c, z): return f(a+b+c+2)/((c+1)*(b+c+2)*(2*z)**(a+b+c+3)) if min(a, b, c) >= 0 else 0.0
def hylleraas(om, z):                             # exp(-z s) s^i t^(2j) u^k, s = r1+r2, t = r1-r2, u = r12
    B = [(i, 2*j, k) for i in range(om+1) for j in range(om+1) for k in range(om+1) if i+2*j+k <= om]; n = len(B); H = np.zeros((n, n)); N = np.zeros((n, n))
    for x, (i, j, k) in enumerate(B):
        for y, (l, m, o) in enumerate(B):
            I = lambda da, db, dc, a=i+l, b=k+o, c=j+m: J(a+da, b+db, c+dc, z)
            N[x, y] = I(2, 1, 0)-I(0, 1, 2); t = 0
            for co, sh in zip((i*l, -z*(i+l), z*z), (-2, -1, 0)):
                if co: t += co*(I(2+sh, 1, 0)-I(sh, 1, 2))
            if j*m: t += j*m*(I(2, 1, -2)-I(0, 1, 0))
            if k*o: t += k*o*(I(2, -1, 0)-I(0, -1, 2))
            for d1, d2 in ((i, o), (l, k)):
                if d2:
                    if d1: t += d1*d2*(I(0, 1, 0)-I(0, -1, 2))
                    t -= z*d2*(I(1, 1, 0)-I(1, -1, 2))
            for d1, d2 in ((j, o), (m, k)):
                if d1*d2: t += d1*d2*(I(2, -1, 0)-I(0, 1, 0))
            H[x, y] = t-(4*Z*I(1, 1, 0)-I(2, 0, 0)+I(0, 0, 2))
    E, V = eigh(H, N, subset_by_index=[0, 0]); return n, E[0], V[B.index((0, 0, 0)), 0]**2/(2*np.pi**2)
for om in (0, 2, 4, 6):
    n, E, c = hylleraas(om, 1.6875 if om == 0 else 1.9); print('helium, %2d terms: E = %.6f, psi_0(0,0)^2 = %.4f' % (n, E, c))
al = 1/137.035999; G = coef*Z*Z*al**10*c
print('ESTIMATE for helium at alpha = 1/137: Gamma = %.2e m c^2 = %.1e eV = %.1e hartree; formal life time hbar/Gamma = %.1f s' % (G, G*510998.95, G/al**2, 6.582e-16/(G*510998.95)))
print('RESULT %s, peak memory %.0f MB' % ('ok' if abs(coef-1.460244) < 1e-5 else 'FAIL', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

# second program for the count of levels of h1+h2 below z - 1/R in the sector: signs of series coefficients (rule of Descartes) instead of matrices; no guesses, A is scanned
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from h2p_B import I, enclose, dn, up
def countX(R, q, A, nmax=1500):
    """X = (xi+1)^s e^{-p xi} sum g_n v^n: sign changes of g_n (>= number of zeros = number of eigenvalues above A); -1 undecided.
    r_n >= 1 reproduces itself when n-1 >= s and 4pn >= 1 + C + (1+s)^2: then no further sign change"""
    R, q, A = I.of(R), I.of(q), I.of(A); p = q.sqrt(); s = R/p-1.; C = s+2.*(s*p)-q-A; lin = 4.*p-2.*s; bd = C+1.+(s+1.).sq()
    sh = np.broadcast(R.a, q.a, A.a).shape; r = -C+I(np.zeros(sh)); chg = np.zeros(sh, int); res = np.full(sh, -1); live = np.ones(sh, bool)
    for n in range(1, nmax):
        live = live & ((r.a > 0) | (r.b < 0)); chg += live & (r.b < 0); k = float(n)
        ok = live & (r.a >= 1) & (n-1 >= s.b) & ((4.*p*k).a >= bd.b); res = np.where(ok, chg, res); live = live & ~ok
        if not live.any(): break
        r = (2.*k*k+lin*k-C-(k-1.-s).sq()*r.inv())/((k+1.)**2)
    return res
def countY(q, A, eps, m, nmax=400):
    """Y = (1-eta^2)^{m/2} eta^eps sum c_k eta^{2k}: sign changes of c_k (>= number of zeros in (0,1) = number of eigenvalues above A); -1 undecided"""
    q, A = I.of(q), I.of(A); sh = np.broadcast(q.a, A.a).shape; b = lambda j: float((j+m)*(j+m+1))
    r = (A+b(eps))/float((eps+2)*(eps+1))+I(np.zeros(sh)); chg = np.zeros(sh, int); res = np.full(sh, -1); live = np.ones(sh, bool)
    for k in range(1, nmax):
        j = 2*k+eps; live = live & ((r.a > 0) | (r.b < 0)); chg += live & (r.b < 0)
        ok = live & (r.a >= .5) & ((A-2.*q+b(j)).a >= .5*(j+2)*(j+1)); res = np.where(ok, chg, res); live = live & ~ok
        if not live.any(): break
        r = (A+b(j)-q*r.inv())/float((j+2)*(j+1))
    return res
def not_above(R, q, iM, iN, eps, m):
    """some A with N_iN(q) <= A and M_iM(R,q) <= -A : then M_iM + N_iN <= 0, the level (iM, iN, m) is not below -2q/R^2"""
    A = np.linspace(-14, 14, 2801)+.003
    for step in range(3):                                                         # refine around the smallest A with N_iN(q) <= A
        qq = np.full(len(A), q); cy = countY(qq, A, eps, m); cx = countX(np.full(len(A), R), qq, -A); good = (cy >= 0) & (cy <= iN)
        if (good & (cx >= 0) & (cx <= iM)).any(): return True
        if not good.any(): return False
        c = A[good].min(); w = A[1]-A[0]; A = np.linspace(c-w, c+w, 801)
    return False
def certify(R, z, N):
    lo, hi = enclose(np.array([R])); e1 = (I(-2.*hi)/(I(R)*I(R))).a[0]; lam = (I(z)-I(1.)/I(R)).b[()]                # lam rounded up, e1 rounded down
    if not lam < e1: return False
    qu = float(dn(dn(-R*R*lam/4)))*(1-1e-13); qg = float(dn(dn(-R*R*dn(lam-e1)/2)))*(1-1e-13) if lam < e1 else 0; qg = float(-R*R*(lam-e1)/2)*(1-1e-12)
    a = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)]                                          # every level but the lowest is >= lam/2
    b = [(1, 0, 0, 0), (0, 1, 0, 0)] if N == 1 else [(2, 0, 0, 0), (0, 1, 0, 0)]                                         # sigma_g partners of the lowest level
    return all(not_above(R, qu, *t) for t in a) and all(not_above(R, qg, *t) for t in b)
if __name__ == '__main__':
    P = [json.loads(l) for l in open(sys.argv[1])]; Q = [json.loads(l) for l in open(sys.argv[2])]
    b1 = [d['n'] for d in P if not certify(d['n']/64, d['L'], 1)]; b2 = [d['n'] for d in Q if not certify(d['n']/64, d['z2'], 2)]
    print('must be False:', certify(1.40625, -.9, 1), certify(2., -.9, 1), certify(1.40625, -.6, 2))
    print('RESULT B levels: one level at %d points, not certified %s ; two levels at %d points, not certified %s : %s' % (len(P), b1, len(Q), b2, 'OK' if not b1 and not b2 else 'FAIL'))

# Program one for the constants a_3^*, a_2^* (Proposition 2.4) and for the upper bounds H_1 (Section 8.3): exact integers and interval arithmetic (mpmath.iv).  usage: python3 one_constants.py [control]
# p_n = return probability of the simple random walk on Z^3 after 2n steps, p_n = C(2n,n) b_n/36^n, n^2 b_n = (10n^2-10n+3) b_(n-1) - 9(n-1)^2 b_(n-2) (checked against b_n = sum_j C(n,j)^2 C(2j,j)).
# Every line "CERTIFIED" is a proved inequality; with "control" five false statements are tried and must all be "REFUSED" (exit status 1).
import mpmath, sys, resource, numpy as np
from fractions import Fraction as Q
from math import comb
from mpmath import iv, mpf
from scipy.optimize import linprog, minimize
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'; bad = 0
def report(ok, text):
    global bad; bad += not ok; print(('CERTIFIED ' if ok else 'REFUSED   ')+text, flush=True)
iv.dps = 40; mpmath.mp.dps = 50; K = 36000; D = 10**40
p = [D]; b0, b1 = 1, 3; den = 36; cb = 2; p.append(cb*b1*D//den)
for n in range(2, K+12):
    b0, b1 = b1, ((10*n*n-10*n+3)*b1-9*(n-1)**2*b0)//(n*n); cb = cb*2*(2*n-1)//n; den *= 36; p.append(cb*b1*D//den)
    if n in (2, 3, 7, 20, 60): assert b1 == sum(comb(n, j)**2*comb(2*j, j) for j in range(n+1))
del b0, b1, cb, den
# a_3* = 1/4 - (3/16)E_3^2, E_3 = mean of ((1/3+u)/(1-u))^(1/2), u = (h/6)^2, E u^n = p_n;  a_2* = (8-E_2^2)/48, E_2 = mean of ((1+8u)/(1-u))^(1/2), u = (cos a cos b)^2, E u^n = a_n^2, a_n = C(2n,n)/4^n.
# Polynomial majorant P(u) of the root in the numerator, checked exactly (Bernstein coefficients, bisection); E u^n (1-u)^(-1/2) = sum_k a_k E u^(n+k).
# Tails: a_k <= (pi k)^(-1/2);  d = 3: p_k <= 2.56 k^(-3/2) (u^k <= exp(-k(1-u)), 1-u >= 4|p|^2/(6 pi^2) near 0, twice);  d = 2: a_k^3 <= (pi(k+1/4))^(-3/2), convex;
# lower bound of the same tail (for coefficients < 0): a_k >= (pi(k+1/2))^(-1/2), so a_k a_(n+k)^2 >= (pi(n+k+1/2))^(-3/2), n <= 8.
def pos(c):
    n = len(c)-1; st = [[sum(Q(comb(i, k), comb(n, k))*c[k] for k in range(i+1)) for i in range(n+1)]]; cnt = 0
    while st:
        b = st.pop(); cnt += 1
        if min(b) > 0: continue
        if b[0] <= 0 or b[-1] <= 0 or cnt > 5000: return False
        L_ = [b[0]]; R_ = [b[-1]]
        while len(b) > 1: b = [(x+y)/2 for x, y in zip(b, b[1:])]; L_.append(b[0]); R_.append(b[-1])
        st += [L_, R_[::-1]]
    return True
a = [D]; al_ = [D]
for k in range(1, K+12): a.append(-((-a[-1]*(2*k-1))//(2*k))); al_.append(al_[-1]*(2*k-1)//(2*k))
def mean_bound(lin, mom_up, mom_lo, tail, deg=8, low=Q(0)):     # upper bound of the mean of ((c0+c1 u)/(1-u))^(1/2)
    Su = [Q(sum(a[k]*mom_up(n+k)//D+1 for k in range(K)), D)+tail for n in range(deg+1)]; Sl = [Q(sum(al_[k]*mom_lo(n+k)//D for k in range(K)), D)+low for n in range(deg+1)]
    u = np.concatenate([np.linspace(0, 1, 2001), np.linspace(0, .05, 500), 1-np.linspace(0, .02, 200)]); r_ = linprog([float(x) for x in Su], A_ub=-np.array([[x**n for n in range(deg+1)] for x in u]), b_ub=-np.sqrt(float(lin[0])+float(lin[1])*u)-3e-6*float(lin[0])**.5, bounds=[(None, None)]*(deg+1), method='highs')
    P = [Q(round(c*10**7), 10**7) for c in r_.x]; s2 = [Q(0)]*(2*deg+1)
    for i in range(deg+1):
        for j in range(deg+1): s2[i+j] += P[i]*P[j]
    s2[0] -= lin[0]; s2[1] -= lin[1]; assert pos(P) and pos(s2); return sum(c*(Su[n] if c > 0 else Sl[n]) for n, c in enumerate(P))
t3 = Q(int(mpmath.ceil(mpf('2.56')/mpmath.sqrt(mpmath.pi)*10**12)), 10**12)/(K-1); t2 = Q(int(mpmath.ceil(2*mpmath.pi**(-1.5)/mpmath.sqrt(K-mpf(1)/4)*10**15)), 10**15)
l2 = Q(int(mpmath.floor(2*mpmath.pi**(-1.5)/mpmath.sqrt(K+mpf(17)/2)*10**15)), 10**15)
E3 = mean_bound((Q(1, 3), Q(1)), lambda n: p[n]+1, lambda n: p[n], t3); A3 = Q(1, 4)-Q(3, 16)*E3*E3
E2 = mean_bound((Q(1), Q(8)), lambda n: a[n]*a[n]//D+1, lambda n: al_[n]*al_[n]//D, t2, low=l2); A2 = (8-E2*E2)/48
print("E_3 <= %.7f, a_3* >= %.7f;  E_2 <= %.7f, a_2* >= %.7f"%(E3, A3, E2, A2))
for val, nm, x in ((A3, 'a_3*', '.1176' if CONTROL else '.1173'), (A2, 'a_2*', '.0194' if CONTROL else '.0192')): report(val >= Q(x), "%s >= %s"%(nm, x))
# upper side: trial state of Section 8.3: flux enters if H > (g^2/2pi) [ (12^(1/2)/6) sum_b (1-cos A_b) + sum_p B_p^2/(2 g^2) ], B = curl A + 2 pi on one plaquette, A = 0 outside a box of 21 x 21 plaquettes. Phases found in floating point, rounded to 6 digits, energy in intervals.
def trial(g2, N=21):
    e = 12**.5/6; k = .5/g2; c = N//2
    def unpack(x): X = np.zeros((N, N+1)); Y = np.zeros((N+1, N)); X[:, 1:N] = x[:N*(N-1)].reshape(N, N-1); Y[1:N, :] = x[N*(N-1):].reshape(N-1, N); return X, Y
    def f(x):
        X, Y = unpack(x); B = X[:, :-1]-X[:, 1:]+Y[1:]-Y[:-1]; B[c, c] += 2*np.pi; gX = e*np.sin(X); gY = e*np.sin(Y); gX[:, :-1] += 2*k*B; gX[:, 1:] -= 2*k*B; gY[1:] += 2*k*B; gY[:-1] -= 2*k*B
        return e*(np.sum(1-np.cos(X))+np.sum(1-np.cos(Y)))+k*np.sum(B*B), np.concatenate([gX[:, 1:N].ravel(), gY[1:N].ravel()])
    x = minimize(f, np.zeros(2*N*(N-1)), jac=True, method='L-BFGS-B', options=dict(maxiter=5000, maxfun=9000, ftol=1e-15, gtol=1e-9)).x; X, Y = unpack(np.rint(x*1e6)); S = F = iv.mpf(0); M6 = iv.mpf(10**6); tot = 0
    for v in np.concatenate([X.ravel(), Y.ravel()]):
        if v: S += 1-iv.cos(iv.mpf(int(v))/M6)
    B = X[:, :-1]-X[:, 1:]+Y[1:]-Y[:-1]
    for i in range(N):
        for j in range(N): v = int(B[i, j]); tot += v; F += (iv.mpf(v)/M6+(2*iv.pi if (i, j) == (c, c) else 0))**2
    assert tot == 0; return g2/(2*iv.pi)*(iv.sqrt(iv.mpf(12))/6*S+F/(2*g2))
for g2, H in ((1, '.500'), (10, '1.90'), (100, '2.93')) if CONTROL else ((1, '.507'), (10, '1.93'), (100, '2.95')):
    v = trial(g2); report(mpf(v.b) <= mpf(H), "upper g^2 = %d: flux enters for H > %s (trial value %s), even L >= 24"%(g2, H, mpmath.nstr(mpf(v.b), 7)))
print("RESULT one_constants: %d statements refused; memory %.0f MB"%(bad, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3))); sys.exit(1 if bad else 0)

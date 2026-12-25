# Program A, part 3 (paper, Section 7): F(R) > 0 for every p = sqrt(q) >= P1. Expansions with exact rational coefficients; the remainders
# are bounded coefficient by coefficient for all t = 1/p in (0, 1/P1]. Usage: a_large.py 11 20
import sys
from fractions import Fraction as Fr
from math import comb
J = int(sys.argv[1]) if len(sys.argv) > 1 else 10; P1 = int(sys.argv[2]) if len(sys.argv) > 2 else 20
t1 = Fr(1, P1)
# polynomials in (z, tau), sigma = 2 - tau: dict (i,k) -> Fraction
def add(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0)+c*v
        if r[k] == 0: del r[k]
    return r
def mul(a, b):
    r = {}
    for (i, k), v in a.items():
        for (j, l), w in b.items(): r[(i+j, k+l)] = r.get((i+j, k+l), 0)+v*w
    return {k: v for k, v in r.items() if v}
def sc(a, c): return {k: v*c for k, v in a.items()} if c else {}
def ddxi(a): return {(i+1, k): -i*v for (i, k), v in a.items() if i}          # d/dxi = -z^2 d/dz
def half(a):                                                                    # value at z = 1/2: polynomial in tau
    r = {}
    for (i, k), v in a.items(): r[(0, k)] = r.get((0, k), 0)+v/Fr(2)**i
    return {k: v for k, v in r.items() if v}
def divlin(a, sgn):                                                             # exact division by sgn*(1-2z)
    r = {}
    for k in {k for (_, k) in a}:
        c = {i: v for (i, kk), v in a.items() if kk == k}; prev = Fr(0)
        for i in range(max(c)+1):
            prev = c.get(i, Fr(0))+2*prev
            if prev: r[(i, k)] = prev*sgn
        assert prev == 0, 'division not exact'
    return r
def shift(a, m):
    assert all(i+m >= 0 for (i, _) in a); return {(i+m, k): v for (i, k), v in a.items()}
def conv(u, j, top): 
    s = {}
    for a in range(max(0, j-top), min(j, top)+1): s = add(s, mul(u[a], u[j-a]))
    return s
Z = {(1, 0): Fr(1)}
def expand(kind):
    # X: xi = 1/z - 1, xi^2-1 = (1-2z)/z^2, u = -p + sum u_j p^-j ; Y: eta = 1/z - 1, 1-eta^2 = -(1-2z)/z^2, u = p + sum u_j p^-j
    u = [{(1, 0): Fr(1), (1, 1): Fr(-1)}] if kind == 'X' else [{(1, 0): Fr(-1)}]
    m = []
    for j in range(J+1):
        hz = add(shift(sc(u[j], 2), -1), sc(u[j], -2))                          # 2 xi u_j
        c = conv(u, j, j); base = add(ddxi(u[j]), c)
        if kind == 'X': mj = sc(half(u[j]), 2)
        else: mj = sc(half(u[j]), -2)
        m.append(mj)
        if j == J: break
        if kind == 'X': u.append(sc(add(base, divlin(shift(add(hz, mj, -1), 2), 1)), Fr(1, 2)))
        else:           # (1-eta^2) 2u_{j+1} = n_j + 2 eta u_j - (1-eta^2)(u_j'+conv)
            u.append(sc(add(divlin(shift(add(hz, mj), 2), -1), base, -1), Fr(1, 2)))
    s = 1 if kind == 'X' else -1                                                # factor of (xi^2-1) resp. (1-eta^2) = s (1-2z)/z^2
    fac = lambda a: shift(add(sc(a, s), shift(sc(a, -2*s), 1)), -2)
    rem = [add(fac(add(ddxi(u[J]), conv(u, J, J))), add(shift(sc(u[J], 2), -1), sc(u[J], -2)), 1 if kind == 'X' else -1)]
    rem += [fac(conv(u, k, J)) for k in range(J+1, 2*J+1)]
    return u, m, rem
def absbound(a, zlo, zhi, taumax):
    """bound of |a| for z in [zlo, zhi], 0<=tau<=taumax: Bernstein coefficients in z (exact), for each power of tau"""
    tot = Fr(0)
    for k in {k for (_, k) in a}:
        c = {i: v for (i, kk), v in a.items() if kk == k}; n = max(c); w = zhi-zlo
        d = [sum((c.get(i, Fr(0))*comb(i, l)*zlo**(i-l) for i in range(l, n+1)), Fr(0))*w**l for l in range(n+1)]
        b = [sum((Fr(comb(i, l), comb(n, l))*d[l] for l in range(i+1)), Fr(0)) for i in range(n+1)]
        tot += max(abs(x) for x in b)*taumax**k
    return tot
uX, mX, rX = expand('X'); uY, mY, rY = expand('Y')
# tau(t) = (t/2) sum_j (m_j(tau) + n_j) t^j, solved as a power series up to t^J
def pm(a, b, top): 
    r = [Fr(0)]*(top+1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i+j <= top: r[i+j] += x*y
    return r
def G(tau, top):      # sum_{j<J} (m_j(tau(t)) + n_j) t^j as polynomial in t, truncated at top
    r = [Fr(0)]*(top+1)
    for j in range(J):
        pw = [Fr(1)]
        coef = {k: v for (_, k), v in mX[j].items()}
        for k in range(max(coef, default=0)+1):
            if k: pw = pm(pw, tau, top)
            if k in coef:
                for i, v in enumerate(pw):
                    if i+j <= top: r[i+j] += coef[k]*v
        for (_, k), v in mY[j].items():
            assert k == 0
            if j <= top: r[j] += v
    return r
tau = [Fr(0)]*(J+1)
for it in range(J+1):
    g = G(tau, J-1); tau = [Fr(0)]+[x/2 for x in g]
FULL = J*(J+4)
g = G(tau, FULL); 
resid = [Fr(0)]*(FULL+2)
for i, v in enumerate(tau): 
    if i: resid[i-1] -= 2*v
for i, v in enumerate(g): resid[i] += v
assert all(resid[i] == 0 for i in range(J)), 'series'
cut = sum(abs(v)*t1**(i-J) for i, v in enumerate(resid) if i >= J)                     # |G_J(p, R_a(p))| <= cut t^J  (FULL holds every term: checked next)
assert all(max((k for (_, k) in mX[j]), default=0)*J+j <= FULL for j in range(J)), 'truncation'
taumax = sum(abs(v)*t1**i for i, v in enumerate(tau)); assert taumax < Fr(1, 5)
eX = sum(absbound(a, Fr(0), Fr(1, 2), taumax+Fr(1, 100))*t1**i for i, a in enumerate(rX))
eYsup = sum(absbound(a, Fr(1, 2), Fr(1), Fr(0))*t1**i for i, a in enumerate(rY))          # whole interval 0 <= eta <= 1
eYnear = sum(absbound(a, Fr(1, 2), Fr(5, 8), Fr(0))*t1**i for i, a in enumerate(rY))       # 3/5 <= eta <= 1
# weight of eta < 3/5 in f Y: <= (1.01/0.4) int_0^.6 f^2 / int_.95^.97 f^2 <= 64/(p-1.05) exp(-0.7 (p-1.05))
RB = Fr(64)/(Fr(P1)-Fr(105, 100))/Fr(271828, 100000)**int(Fr(7, 10)*(Fr(P1)-Fr(105, 100)))
eY = eYnear+RB*eYsup
assert eYsup*t1**J < Fr(1, 10**5)                                                       # used in the bounds 0.4 <= Y/f <= 1.01
# exponential term of N: <= 22 p^2 e^{-1.94 p} <= CE t^J ; e^{1.94*20} etc. from e > 2.71828
E = Fr(271828, 100000); assert P1 >= 20 and Fr(194, 100)*P1 > J+2
CE = Fr(22)*Fr(P1)**(J+2)/E**(194*P1//100)
usm = max(sum(absbound(uY[j], Fr(1, 2), Fr(1), Fr(0))*t1**j for j in range(1, J+1)), sum(absbound(uX[j], Fr(0), Fr(1, 2), taumax)*t1**j for j in range(1, J+1)))
assert usm < Fr(3, 100)                                                               # hypothesis of Lemma 7.2
C = (cut+eX+eY+CE)/2                                                                    # |R(p) - R_a(p)| <= C t^J because M_R = 2<xi> >= 2
# main inequality: (4q - R_a - d)[R_a'(q) - h B/2 - 2d/h] - 2(R_a + d) > 0, h = theta t^2, R_a = 2/t - sum tau_i t^(i-1)
Ra = {-1: Fr(2)}
for i in range(1, J+1): Ra[i-1] = Ra.get(i-1, Fr(0))-tau[i]
dR = {1: Fr(1)}                                                                         # dR_a/dq = (t/2) dR_a/dp
for i in range(2, J+1): dR[i+1] = tau[i]*(i-1)/2
fq = {-2: Fr(4)}
for k, v in Ra.items(): fq[k] = fq.get(k, Fr(0))-v
Q = {}
for a, x in fq.items():
    for b, y in dR.items(): Q[a+b] = Q.get(a+b, Fr(0))+x*y
for k, v in Ra.items(): Q[k] = Q.get(k, Fr(0))-2*v
low = {k: v for k, v in Q.items() if k < 3 and v}
theta = Fr(1)
# |d^2 R_a/dq^2| <= B t^3 on [q, q+h]: R_a'(q) = t + sum tau_i (i-1)/2 t^(i+1), dt/dq = -t^3/2
B = (1+sum(abs(tau[i])*(i-1)*(i+1)/2*t1**i for i in range(2, J+1)))/2
loss = 4*(theta*B/2 + 2*C*t1**(J-7)/theta)     # (4/t^2)(h B t^3/2 + 2 C t^J/h) <= t^3 (2 theta B + 8 C t^(J-7)/theta)
small = C*t1**(J-3)*(dR[1]*t1+sum(abs(v)*t1**k for k, v in dR.items() if k > 1)+2)      # terms with d outside
rest = sum(abs(v)*t1**(k-3) for k, v in Q.items() if k > 3)
margin = Q[3]-rest-loss-small
f = lambda x: '%.4g' % float(x)
print('J', J, 'P1', P1, 'n_j', [str(v.get((0, 0), 0)) for v in mY[:5]], 'tau', [str(x) for x in tau[:6]])
print('low order terms of Q (must be none):', low, ' leading Q3 =', Q[3], ' eX', f(eX), 'eYsup', f(eYsup), 'eYnear', f(eYnear), 'eY', f(eY), 'cut', f(cut), 'CE', f(CE), 'C', f(C), 'taumax', f(taumax), 'usm', f(usm))
print('q-loss', f(loss), 'rest', f(rest), 'small', f(small), 'margin', f(margin))
Rs = 2*P1-1+sum(abs(tau[i])*t1**(i-1) for i in range(2, J+1))+C*t1**J
print('RESULT A tail F > 0 for p >= %d, i.e. for all R >= %.6f: %s' % (P1, float(Rs), 'OK' if margin > 0 and not low and Q[3] > 0 else 'FAIL'))

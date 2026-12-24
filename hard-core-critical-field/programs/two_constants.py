# Program two for the constants a_3^*, a_2^* (Proposition 2.4) and for the upper bounds H_1 (Section 8.3), written separately from program one: ball arithmetic (Arb through python-flint, every operation rounded outward).  usage: python3 two_constants.py [control]
import flint, sys, resource, numpy as np
from flint import arb, fmpz, ctx
from math import comb
from scipy.optimize import minimize
CONTROL = 'control' in sys.argv[1:]; refused = 0; ctx.prec = 80
def say(ok, text):
    global refused; refused += not ok; print(('CERTIFIED ' if ok else 'REFUSED   ')+text, flush=True)
def lo(x): return arb(x.lower())
def hi(x): return arb(x.upper())
def rng(a, b): m = (a+b)/2; return arb(m.mid(), ((b-a)/2).abs_upper()*(1+arb(2)**-60))
pi = arb.pi(); gm = lambda n: arb(fmpz(n)).__truediv__(24).gamma(); g0 = arb(6).sqrt()/(32*pi**3)*gm(1)*gm(5)*gm(7)*gm(11)/6; print('G(0) =', g0.str(16))     # Watson's constant
# E_3, E_2 by powers of v = 1-u: ((1+3u)/(3(1-u)))^(1/2) = (4/3)^(1/2) v^(-1/2) (1-3v/4)^(1/2), ((1+8u)/(1-u))^(1/2) = 3 v^(-1/2) (1-8v/9)^(1/2); (1-xv)^(1/2) = sum c_k x^k v^k, c_0 = 1, c_k < 0; E v^(k-1/2) = sum_n b_n E u^n
M = 2500; p = []; b0, b1 = 1, 3
for n in range(M):
    b = 1 if n == 0 else 3 if n == 1 else ((10*n*n-10*n+3)*b1-9*(n-1)**2*b0)//(n*n)
    if n > 1: b0, b1 = b1, b
    if n in (4, 9, 40): assert b == sum(comb(n, j)**2*comb(2*j, j) for j in range(n+1))
    p.append(arb(fmpz(comb(2*n, n)*b))/arb(fmpz(36**n)))
tail3 = 6*g0-sum(p, arb(0)); assert tail3 > 0; ctx.prec = 200
def mom3(k):                                          # |b_n| falls for n >= M > k; sum_{n >= M} p_n = 6 G(0) - partial sum
    al = arb(k)-arb(1)/2; b = arb(1); s = arb(0)
    for n in range(M): s += b*p[n]; b = b*(arb(n)-al)/(n+1)
    T = abs(b)*tail3; return s+rng(-hi(T), hi(T)) if k else s+rng(arb(0), hi(T))
M2 = 4000; q2 = [arb(1)]
for n in range(1, M2+1): q2.append(q2[-1]*(arb(2*n-1)/(2*n))**2)
def mom2(k):                                          # E u^n = q2[n] <= 1/(pi n); |b_n| <= |b_M| (M/n)^(k+1/2) for n > M: tail <= |b_M|/(pi (k+1/2)); k = 0 in closed form
    if k == 0: return pi/(arb(3)/4).gamma()**4
    al = arb(k)-arb(1)/2; b = arb(1); s = arb(1)
    for n in range(1, M2+1): b = b*(arb(n-1)-al)/n; s += b*q2[n]
    T = hi(abs(b)/(pi*(arb(k)+arb(1)/2))); return s+rng(-T, T)
def series(x, mom, K):
    E = mom(0); c = arb(1)
    for k in range(1, K): c = c*(arb(2*k-3)/(2*k)); E += c*x**k*mom(k)
    return E+rng(-x**K/(1-x), arb(0))                 # |c_k| <= 1, 0 <= E v^(k-1/2) <= 1
E3 = series(arb(3)/4, mom3, 60)*(arb(4)/3).sqrt(); A3 = arb(1)/4-arb(3)/16*E3*E3; E2 = 3*series(arb(8)/9, mom2, 130); A2 = (8-E2*E2)/48; f = lambda z: "[%s, %s]"%(lo(z).str(9, radius=False), hi(z).str(9, radius=False)); print("E_3 in", f(E3), " a_3* in", f(A3)); print("E_2 in", f(E2), " a_2* in", f(A2))
for v, nm, x in ((A3, 'a_3*', '0.1176' if CONTROL else '0.1173'), (A2, 'a_2*', '0.0194' if CONTROL else '0.0192')): say(bool(v >= arb(x)), "%s >= %s"%(nm, x))
if not CONTROL: say(bool(A3 >= arb('0.117407')) and bool(A3 <= arb('0.117450')) and bool(A2 >= arb('0.019270')) and bool(A2 <= arb('0.019272')), "a_3* in [0.117407, 0.117450], a_2* in [0.019270, 0.019272]")
# upper side: energy of the trial vortex, phases from a floating minimisation (sites 0..M+1, bonds that touch the rim are 0), rounded to 6 digits, energy in balls
def vortex(g2, M=20):
    k = .5/g2; eb = 12**.5/6; n = np.zeros((M+1, M+1)); n[M//2, M//2] = 2*np.pi; z = (M+1)*M
    def F(x):
        a1 = np.zeros((M+1, M+2)); a2 = np.zeros((M+2, M+1)); a1[:, 1:-1] = x[:z].reshape(M+1, M); a2[1:-1, :] = x[z:].reshape(M, M+1); B = n+a1[:, :-1]+a2[1:, :]-a1[:, 1:]-a2[:-1, :]; G = 2*k*B
        d1 = eb*np.sin(a1); d1[:, :-1] += G; d1[:, 1:] -= G; d2 = eb*np.sin(a2); d2[1:, :] += G; d2[:-1, :] -= G; return eb*((1-np.cos(a1)).sum()+(1-np.cos(a2)).sum())+k*(B*B).sum(), np.concatenate([d1[:, 1:-1].ravel(), d2[1:-1, :].ravel()])
    xi = [int(round(v*10**6)) for v in minimize(F, np.zeros(2*z), jac=True, method='L-BFGS-B', options=dict(maxiter=4000, maxfun=6000, ftol=1e-14, gtol=1e-9)).x]; n1 = np.zeros((M+1, M+2), object); n2 = np.zeros((M+2, M+1), object); n1[:] = 0; n2[:] = 0
    for t, v in enumerate(xi[:z]): n1[t//M, 1+t % M] = v
    for t, v in enumerate(xi[z:]): n2[1+t//(M+1), t % (M+1)] = v
    s = sum((1-(arb(v)/10**6).cos() for v in xi), arb(0)); F_ = arb(0); tot = 0
    for i in range(M+1):
        for j in range(M+1): c = int(n1[i, j]+n2[i+1, j]-n1[i, j+1]-n2[i, j]); tot += c; b = arb(c)/10**6+(2*pi if (i, j) == (M//2, M//2) else 0); F_ += b*b
    assert tot == 0; return (arb(12).sqrt()/6*s+F_/(2*g2))*g2/(2*pi)
for g2, H in zip((1, 10, 100), ('0.500', '1.90', '2.93') if CONTROL else ('0.507', '1.93', '2.95')): v = vortex(g2); say(bool(v <= arb(H)), "upper g^2 = %d: flux enters for H > %s (trial value %s), even L >= 24"%(g2, H, hi(v).str(7, radius=False)))
print("RESULT two_constants: %d statements refused; memory %.0f MB"%(refused, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3))); sys.exit(1 if refused else 0)

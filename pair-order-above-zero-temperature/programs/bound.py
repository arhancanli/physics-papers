# The lower bound B(T) of the order for ALL 0 < T <= T_0 (t = 1), with interval arithmetic (mpmath.iv); kappa_M is bounded from above in exact rational arithmetic.
import math, sys
from fractions import Fraction as Fr
import mpmath as mp
from mpmath import iv
iv.dps = 25; mp.mp.dps = 30; bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ") + text, flush=True)
lo = lambda x: mp.mpf(x.a); hi = lambda x: mp.mpf(x.b)
# lattice integral w_3 = (2 pi)^-3 int dp / sum_j 2(1 - cos p_j) = Watson's integral / 6 (Gamma product of Glasser and Zucker), with an independent numerical value
W = mp.sqrt(6)/(32*mp.pi**3)*mp.gamma(mp.mpf(1)/24)*mp.gamma(mp.mpf(5)/24)*mp.gamma(mp.mpf(7)/24)*mp.gamma(mp.mpf(11)/24)/6
num = mp.quad(lambda s: (mp.exp(-2*s)*mp.besseli(0, 2*s))**3, [0, 1, 4, 16, 64, 256, 1024])+mp.quad(lambda u: 2/u**2*(mp.exp(-2/u**2)*mp.besseli(0, 2/u**2))**3/u if u else 0, [0, 1/mp.mpf(32)])
say(abs(W-num) < 1e-9, f"w_3 = {mp.nstr(W, 12)}, by quadrature {mp.nstr(num, 12)}"); w3 = iv.mpf([W-mp.mpf(10)**-20, W+mp.mpf(10)**-20])
def kappa(M):
    # largest eigenvalue of S1 S1' + S2 S2' for spins S, S' <= M/2: Collatz-Wielandt with rational numbers in a basis in which S+, S- have integer entries
    best = Fr(0)
    for a in range(M, -1, -2):
        for b in range(a, -1, -2):
            for tot in range(a+b+1):
                st = [(p, tot-p) for p in range(max(0, tot-b), min(a, tot)+1)]; ix = {s: i for i, s in enumerate(st)}
                R = [[] for _ in st]      # row i: (j, entry); p = number of up letters of the first spin, a-p down
                for (p, q), j in ix.items():
                    if (p+1, q-1) in ix: R[ix[p+1, q-1]].append((j, Fr((a-p)*q, 2)))
                    if (p-1, q+1) in ix: R[ix[p-1, q+1]].append((j, Fr(p*(b-q), 2)))
                v = [1.]*len(st)
                for _ in range(400): u = [sum(float(e)*v[j] for j, e in r)+v[i] for i, r in enumerate(R)]; m = max(u); v = [x/m for x in u]
                v = [Fr(round(x*10**9)+1, 10**9) for x in v]; best = max(best, max(sum(e*v[j] for j, e in r)/v[i] for i, r in enumerate(R)))
    return best
def phi_low(N, q):                       # lower bound of phi_N at the point q (interval): solve s tanh s = q from outside
    a, b = lo(q), hi(q); s = mp.findroot(lambda s: s*mp.tanh(s)-b, mp.sqrt(b)+b); su = s*(1+mp.mpf(10)**-15)
    th = lambda x: (iv.exp(x)-iv.exp(-x))/(iv.exp(x)+iv.exp(-x))
    assert lo(iv.mpf(su)*th(iv.mpf(su))) >= b; su = iv.mpf(su); r = iv.mpf(0)
    for n in range(N+1): r += (1 if n == 0 else 2)*iv.mpf(a)/(su*su+(iv.pi*n)**2)
    return r
def data(M, J, T2):                      # lower bound of e, upper bound of pi_0, at the upper end T2
    T2 = iv.mpf(T2); eta = iv.log(1+iv.mpf(2)**(2*M+8)*iv.exp(-iv.mpf(J)/T2))
    e = iv.mpf(M*M)/8-T2*((2*M+5)*iv.log(iv.mpf(2))+eta)/24; k = kap[M]; return e, 1-2*e/(iv.mpf(k.numerator)/k.denominator)
def B(e, p0, ph, a, w):                  # increasing in G only if G > w a; otherwise no conclusion
    G = e*ph; return G*G-w*((1+2*p0)*a*a+2*a*G) if lo(G-w*a) > 0 else iv.mpf(-99)
def low_T(M, J):                         # T <= 1/20, 2 pi N T <= 6 < 2 pi (N+1) T: a <= 3/pi + T/2, phi >= (2/pi)(q/s) arctan(q/s) - 1/q, q >= 60, s <= q(1+1e-9)
    e, p0 = data(M, J, mp.mpf(1)/20); r = iv.mpf(1)/(1+iv.mpf(10)**-9); ph = 2/iv.pi*r*iv.mpf([mp.atan(lo(r))-mp.mpf(10)**-20, 1])-iv.mpf(1)/60
    return lo(B(e, p0, iv.mpf(lo(ph)), 3/iv.pi+iv.mpf(1)/40, w3))
def point(M, J, T1, T2, w):
    e, p0 = data(M, J, T2); best = None
    if lo(e) <= 0: return mp.mpf(-99), 0
    Nm = int(6/(2*math.pi*float(T2)))
    for N in sorted({0, 1, 2, Nm, Nm+1, max(Nm-1, 0), Nm//2}):
        a = iv.mpf(2*N+1)*iv.mpf(T2)/2; ph = phi_low(N, 3/iv.mpf(T1))
        if lo(e*iv.mpf(lo(ph))-w*a) <= 0: continue
        v = lo(B(iv.mpf(lo(e)), iv.mpf(hi(p0)), iv.mpf(lo(ph)), a, w))
        if best is None or v > best[0]: best = (v, N)
    return best or (mp.mpf(-99), 0)
def all_T(M, J, T0, n=400):
    m = low_T(M, J); g = [mp.mpf(1)/20*(mp.mpf(T0)*20)**(mp.mpf(i)/n) for i in range(n+1)]; at = 0
    for T1, T2 in zip(g, g[1:]):
        v, N = point(M, J, T1, T2, w3)
        if v < m: m, at = v, T2
    return m, at
kap = {M: kappa(M) for M in (1, 2, 3, 4, 5, 6, 8)}
print("INFO  kappa_M <= " + ", ".join(f"{M}: {float(k):.6f}" for M, k in kap.items()))
for M, J, T0, need in ((4, 30, 1.2, .02), (5, 40, 2.5, .14), (6, 60, 3.8, .15), (8, 100, 6.2, .9)):
    m, at = all_T(M, J, T0); l = low_T(M, J)
    say(m > need, f"M = {M}, J >= {J} t: B(T) >= {float(m):.4f} for all 0 < T <= {T0} t (T <= t/20: {float(l):.3f}); 4B/M^4 >= {4*float(m)/M**4:.2e}")
x = point(5, 40, mp.mpf('2.8'), mp.mpf('2.8'), w3)[0]; say(x < 0, f"control, must fail: M = 5, T = 2.8 t: {float(x):.3f}")
for M in (1, 2, 3):
    b = max(float(low_T(M, 1000)), max(float(point(M, 1000, mp.mpf(T), mp.mpf(T), w3)[0]) for T in (.05, .1, .2, .3, .5, .8, 1.2)))
    say(b < 0, f"control, must fail: M = {M}: largest value of the bound at seven temperatures and below t/20: " + (f"{b:.5f}" if b > -99 else "none, the bound says nothing"))
def I2(L): return sum(1/(4-2*math.cos(2*math.pi*a/L)-2*math.cos(2*math.pi*b/L)) for a in range(L) for b in range(L) if a or b)/L**2
def B2(T, L, w):                         # square lattice, M = 5, J infinite: number of bonds 2V
    e = iv.mpf(25)/8-iv.mpf(T)*15*iv.log(iv.mpf(2))/16; p0 = 1-2*e/(iv.mpf(kap[5].numerator)/kap[5].denominator); out = -99
    for N in range(0, int(3/T)+2):
        a = iv.mpf(2*N+1)*iv.mpf(T)/2; G = e*phi_low(N, 2/iv.mpf(T)); out = max(out, float(lo(G*G-w*((1+2*p0)*a*a+2*a*G))))
    return out
r = []
for L in (8, 32, 128, 512): w = I2(L); r.append((L, w, B2(1, L, iv.mpf(w))))
say(r[-1][2] < 0 and r[-1][2] < r[0][2] and all(abs(q[1]-p[1]-math.log(4)/(2*math.pi)) < .004 for p, q in zip(r, r[1:])), "control, must fail: dimension two, M = 5, T = t: " + ", ".join(f"L = {L}: I = {w:.3f}, B = {b:.3f}" for L, w, b in r) + " (I grows by log 4/(2 pi) = .221 per factor 4)")
# Lemma (phi_N convex and decreasing in q = s tanh s), sampled
def ph(N, s): return s*mp.tanh(s)*sum((1 if n == 0 else 2)/(s*s+(mp.pi*n)**2) for n in range(N+1))
w = 0
for N in (0, 1, 2, 5, 20):
    S = [mp.mpf(i)/8 for i in range(1, 240)]; Q = [s*mp.tanh(s) for s in S]; F = [ph(N, s) for s in S]; sl = [(F[i+1]-F[i])/(Q[i+1]-Q[i]) for i in range(len(S)-1)]
    w += sum(x > 0 for x in sl)+sum(sl[i+1] < sl[i]-mp.mpf(10)**-22 for i in range(len(sl)-1))
say(w == 0, "phi_N decreasing with increasing slopes at 239 points for N = 0, 1, 2, 5, 20")
print("INFO  no order above 6 M t/log 2: " + ", ".join(f"M = {M}: {6*M/math.log(2):.1f} t" for M in (4, 5, 6, 8)))
print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")

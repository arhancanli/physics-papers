# The two-level rule on a model that can be solved: antiferromagnetic Ising ring in a transverse field, H_N = sum z_i z_(i+1) - h sum x_i (S commutes with the shift by one atom; odd rings are frustrated).
# Z_N(b) is known for every N and b, so the eigenvalues of S are known too. 1. formula against exact diagonalisation; 2. true data at (2n,2b) against the step from (n,b); 3. controls.
import sys, itertools, numpy as np
from mpmath import mp, mpf, cosh, sinh, sqrt, cos, pi, log, exp, quad
mp.dps = 50; ok = True
def need(n, c):
    global ok
    if not c: ok = False; print('FAIL', n)
def Z(N, b, h):
    def prod(half):
        C = S = mpf(1)
        for j in range(N):
            k = 2*pi*(j+(mpf(1)/2 if half else 0))/N; e = 2*(h-1) if (not half and j == 0) else 2*sqrt(1+h*h-2*h*cos(k)); C *= 2*cosh(b*e/2); S *= 2*sinh(b*e/2)
        return C, S
    Ca, Sa = prod(True); Cp, Sp = prod(False); return (Ca+Sa+Cp-Sp)/2 if N % 2 == 0 else (Cp+Sp+Ca-Sa)/2
def exact(N, b, h):
    d = 2**N; H = np.zeros((d, d))
    for s in range(d):
        z = [1-2*((s >> i) & 1) for i in range(N)]; H[s, s] = sum(z[i]*z[(i+1) % N] for i in range(N))
        for i in range(N): H[s ^ (1 << i), s] -= h
    return np.exp(-b*np.linalg.eigvalsh(H)).sum()
for N in (3, 4, 5, 6):
    z = exact(N, .7, .6); need('formula N=%d' % N, abs(float(Z(N, mpf('.7'), mpf('.6')))/z-1) < 1e-11)
def spectrum(n, b, h):
    f = lambda k: log(2*cosh(b*sqrt(1+h*h-2*h*cos(k)))); al = exp(quad(f, [0, pi/2, pi])/pi)
    N = 2*int(40*b)+2*n+1; N = min(N, 1001); y = (1-Z(N, b, h)/al**N)**(mpf(1)/N) if Z(N, b, h) < al**N else mpf(0); return al, y
def data(n, b, h):
    al, y = spectrum(n, b, h); T = lambda N, t: Z(N, 2*t, h)/Z(N, t, h)**2; zz = Z(n, b, h)/al**n; u = zz-1-y**n
    return [max(u, mpf(0)), 1-y**n, max(2*T(n, b)-1, mpf(0)), max(2*T(n, 2*b)-1, mpf(0)), max(1-2*T(2*n, b), mpf(0))]
def f3(t): return t
def squeeze(S1, S2, G):
    G = max(G, mpf(0))
    if G >= .25 or S1 >= 3-2*G: return None
    s = G/(1-2*G); S = S2-s*s; return (s, sqrt(S/2), sqrt(S-1), S) if S > 1 else None
def tail(v, e, t):
    if t >= .55 or v > .04: return None
    r = mpf('.4')
    for _ in range(40): r = min(r, (v*(1-r)+e*t*t/(1-r))/(1-r-t), (v+3*r*r+(e*t*t+2*t*r*r)/(1-r)**2)/2)
    return r
def step(D, n):                                                                     # typed again from the text, floating point
    u, d, e1, e2, v = D; nu = 2+mpf(1)/n; c = 1-d; q2 = 1+c*c; S1 = (1+e1)*(2+u)**2/2; S2 = (1-v)*q2**2/2; A = squeeze(S1, S2, S1-S2 if 2*(1-v)*c*q2 < (1+e1)*(2+u) else (1+e1)*(2-d+u)**2/2-S2)
    if A is None: return None
    s, x0, x1, S = A; o = 1-c**nu+u**nu
    if x0**nu+x1**nu-s**nu <= o*o: return None
    x = 1-(s**nu+o*o)/x0**nu; q = x**(2/nu); z = s/x0; t1 = (2+s*s)/q2**2; t2 = 1-((1+v)/(1-v))**2/2; dn = 1-sqrt(q)
    for _ in range(4):
        B = squeeze((1+e2)*(2+z)**2/2, t2*(1+q)**2, (1+e2)*((2+z)**2 if 4*t2*sqrt(q)*(1+q) < (1+e2)*(2+z) else (2-dn+z)**2)/2-t2*(1+q)**2)
        if B is None: return None
        s2 = B[0]; E1 = 2*(2+s2*s2)/(1+q)**2-1; r = tail(v, E1, t1)
        if r is None: return None
        rp = 2*r*r/(1-v); t2 = max(t2, (1-rp)**2/2)
    DD = E1+1-(1-rp)**2; E2 = 4*DD/(1-rp)**2+8*rp**4/(1-rp)**4; v4 = 1-(S/(2+u**4))**2; r4 = tail(v4, 2*(2+s2**4)/(1+q*q)**2-1, (2+s**4)/(1+c**4)**2)
    if r4 is None: return None
    rr = 2*r4*r4/(1-v4); return [z*z, 1-q, E1, E2, 1-(1-rr)**2]
n_used = 0; tight = 0
for h in ('.15', '.25', '.35', '.5', '.6'):
    for n in (6, 8, 12, 16, 24):
        for ratio in ('.6', '1', '1.7'):
            b = mpf(ratio)*n; hh = mpf(h); D = data(n, b, hh)
            if max(D) > .03: continue
            N = step([x+mpf(10)**-30 for x in D], n)
            if N is None: continue
            T = data(2*n, 2*b, hh); n_used += 1; tiny = mpf(10)**-25; bad = [i for i in range(5) if T[i] > N[i]+tiny]; need('step h=%s n=%d b=%s component %s' % (h, n, mp.nstr(b, 4), bad), not bad); tight = max([tight]+[float(T[i]/N[i]) for i in range(5) if N[i] > 1e-20])
print('solvable ring: %d starts inside the region of the rule, every true number at (2n,2b) below the predicted one; largest ratio true/predicted %.3f' % (n_used, tight)); need('enough cases', n_used >= 15)
for h in ('1.3', '2'):                                                              # one level: the data must not exist
    D = data(12, mpf(12), mpf(h)); print('control h=%s (one ground state): d = %.3f e1 = %.3f' % (h, D[1], D[2])); need('control', D[1] > .3 and D[2] > .3 and step(D, 12) is None)
# random consistent data for the two lemmas on weights
rng = np.random.default_rng(5); m1 = m2 = 1e9; cnt = 0
for _ in range(60000):
    k = rng.integers(3, 9); eps = 10**rng.uniform(-7, -1.3); w = np.concatenate([[.5+rng.normal()*eps**.5/2, .5], rng.random(k-2)*eps/(k-2)]); w = np.sort(np.abs(w)/np.abs(w).sum())[::-1]; p = (w**2).sum(); v = max(0, 1-2*p); e = max(0, 2*(w**4).sum()/p**2-1)
    if p < .55 and v <= .04: m1 = min(m1, float(tail(mpf(v), mpf(e), mpf(p)))-(1-w[0]-w[1])); cnt += 1
    X = np.sort(np.concatenate([1-rng.random(2)*eps, rng.random(k-2)*eps]))[::-1]; A = squeeze(mpf(X.sum()), mpf((X**2).sum()), mpf(X.sum()-(X**2).sum()))
    if A: m2 = min(m2, float(A[0])-X[2:].sum(), X[0]-float(A[1]), X[1]-float(A[2]))
print('weights: %d random lists, smallest margins %.1e (Lemma 7), %.1e (Lemma 6)' % (cnt, m1, m2)); need('lemmas', m1 > -1e-15 and m2 > -1e-15)
print('ALL OK' if ok else 'FAILED')

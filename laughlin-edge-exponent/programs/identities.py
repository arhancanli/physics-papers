"""Tests of single steps of the proofs (floating point); tests 1, 2 and 4 contain controls that must fail:
1 formula (3.7) for kappa; 2 loop equation (3.4) by sampling; 3 Lemma 4.1 to first order in s; 4 the sign of the entropy term in the quoted
free energy formula (4.2), against exact partition functions at beta = 2; 5 Theorem 3 at m = 1 from an exact formula; 6 the ground state condition of Proposition 2.1."""
import numpy as np, resource
from math import lgamma, log, pi, comb, factorial as f, sqrt
bad = 0
def check(name, ok, text):
    global bad; bad += not ok; print(("ok   " if ok else "FAIL ")+name+": "+text)
rng = np.random.default_rng(7)
# 1. kappa(x) = int K_v(x,y) dmu0(y), v = conj(x)^(r-1)
rr, wr = np.polynomial.legendre.leggauss(300); rr = (rr+1)/2; wr = wr*rr; th = 2*pi*(np.arange(512)+.5)/512
Y = (rr[:, None]*np.exp(1j*th)).ravel(); wt = np.repeat(wr, 512)/512; e = c = 0
for r in (1, 2, 3, 5):
    for x in (0.3+0.2j, -0.7+0.5j, 1.1-0.2j, 0.4-1.05j):
        q = np.sum(wt*(np.conj(x)**(r-1)-np.conj(Y)**(r-1))/(x-Y)); X = np.conj(x)
        k = X**r*(1-1/r) if abs(x) <= 1 else X**(r-1)/x-1/(r*x**r); e = max(e, abs(q-k)); c = max(c, abs(q-(X**r if abs(x) <= 1 else X**(r-1)/x)))
check("1 kappa", e < 1e-3 < .5 < c, f"error {e:.0e}; CONTROL without the second term {c:.2f}")
# 2. loop equation
def loop(m, N, q, j, r, ch=3000, sw=500):
    x = (rng.normal(size=(ch, N))+1j*rng.normal(size=(ch, N)))/2; st = 0.8/sqrt(m*N); A = np.zeros(ch); C = np.zeros(ch); n = 0
    for t in range(sw):
        for i in range(N):
            y = x[:, i]+st*(rng.normal(size=ch)+1j*rng.normal(size=ch)); o = np.delete(np.arange(N), i)
            d = 2*m*(np.log(np.abs(y[:, None]-x[:, o])).sum(1)-np.log(np.abs(x[:, i][:, None]-x[:, o])).sum(1))-m*N*(np.abs(y)**2-np.abs(x[:, i])**2)
            ok = np.log(rng.random(ch)) < d; x[ok, i] = y[ok]
        if t < 100 or t % 2: continue
        P = [np.sum(x**u, axis=1) for u in range(j+1)]; g = [np.ones(ch, complex)]
        for a in range(1, j+1): g.append(-q/a*sum(P[u]*g[a-u] for u in range(1, a+1)))
        v = np.conj(x)**(r-1); S = sum((v[:, a]-v[:, b])/(x[:, a]-x[:, b]) for a in range(N) for b in range(a)); G = np.conj(g[j-r])
        D = -q*sum(g[j-1-u]*(x**u*v).sum(1) for u in range(j)); A += (g[j]*G*(m*S-m*N*(v*np.conj(x)).sum(1))+G*D).real; C += (g[j]*G*m*S+G*D).real; n += 1
    return A.mean()/n, A.std()/n/sqrt(ch), C.mean()/n
for a in ((1, 3, 1, 2, 2), (2, 4, 2, 2, 1), (3, 4, 3, 3, 2), (3, 5, 1, 3, 2)):
    s = loop(*a); check(f"2 loop (m,N,q,j,r)={a}", abs(s[0]) < 4*s[1] < abs(s[2]), "sum %.3f +- %.3f; CONTROL without confinement %.2f" % s)
# 3. boundary of the deformed disc
s = 1e-3
for r in (2, 4):
    t = 2*pi*np.arange(4096)/4096; z = np.exp(1j*t); h = s/50; w = lambda u: np.conj(u)**(r-1)
    for _ in range(50): a = w(z); b = w(z+h/2*a); c = w(z+h/2*b); d = w(z+h*c); z = z+h/6*(a+2*b+2*c+d)
    dz = np.fft.ifft(1j*np.fft.fftfreq(4096, 1/4096)*np.fft.fft(z))*2*pi/4096; area = (np.conj(z)*dz).imag.sum()/2; y = 0.4+0.3j
    Cb = np.sum((np.conj(z)-1/z)*dz/(z-y))/(2j*pi)
    check(f"3 deformed disc r={r}", abs(area/pi-1) < 1e-12 and abs(Cb/s-y**(r-1)) < 5e-3 and abs(Cb/s-y**r) > .05, f"area/pi-1 = {area/pi-1:.0e}; Cauchy integral/s = {Cb/s:.4f}, expected {y**(r-1):.4f}")
# 4. beta = 2, V = a(|z|^2-t Re z^2)/(2(1-t^2)): uniform density a/(pi(1-t^2)) on an ellipse, energy 3/8+log(a)/4, exact partition function
def lZ(N, a, t): return lgamma(N+1)+sum(log(pi)+lgamma(j+1)+0.5*log(1-t*t)-(j+1)*log(N*a) for j in range(N))
for N in (100, 1000):
    for a, t in ((2.0, 0.0), (1.0, 0.5)):
        d = lZ(N, a, t)-lZ(N, 1, 0)+2*N*N*log(a)/4; I = log(a/(1-t*t))     # I = change of the entropy integral; the energy at finite theta contributes -N I
        check(f"4 sign, N={N}, a={a}, t={t}", abs(d+N*I-.5*N*I) < 1e-6*N < abs(d+N*I+.5*N*I), f"rest {d:.4f}; with +(beta N/4) {-.5*N*I:.4f}; CONTROL with the printed sign {-1.5*N*I:.4f}")
    a, t = .75, .5; d = lZ(N, a, t)-lZ(N, 1, 0)+2*N*N*log(a)/4; check(f"4 equal density 1/pi, ellipse, N={N}", abs(d) < 1e-6*N, f"free energy difference {d:.1e} (the situation of Lemma 4.3)")
# 5. m = 1, every q: a_j = sum over partitions of j with at most q rows of s(1^q)^2 prod(1-content/N)
def parts(n, rows, mx):
    if n == 0: yield (); return
    if rows:
        for a in range(min(n, mx), 0, -1):
            for r in parts(n-a, rows-1, a): yield (a,)+r
def aj(q, N, j):
    s = 0
    for mu in parts(j, q, j):
        v = list(mu)+[0]*(q-len(mu)); d = p = 1.0
        for i in range(q):
            for l in range(i+1, q): d *= (v[i]-v[l]+l-i)/(l-i)
            for c in range(v[i]): p *= 1-(c-i)/N
        s += d*d*p
    return s
for q in (1, 2, 3):
    R = [[aj(q, N, j)/comb(q*q+j-1, j) for j in (2, 5, 10)] for N in (100, 10**4)]
    check(f"5 m=1, q={q}", all(abs(x-1) < .01 for x in R[1]), "a_j/B_j, j=2,5,10: N=100: %.4f %.4f %.4f; N=10000: %.6f %.6f %.6f" % tuple(R[0]+R[1]))
# 6. H = sum of projections on relative angular momentum m-2 plus omega L: largest omega for which the Laughlin state is the ground state
def lower(s, l, m):               # annihilation in orbital l: factor and new state (fermions for odd m, bosons for even m)
    i = s.index(l); return ((-1)**i if m % 2 else sqrt(s.count(l))), s[:i]+s[i+1:]
def lift(s, l, m):                # creation in orbital l
    if m % 2 and l in s: return 0, None
    i = sum(x < l for x in s); return ((-1)**i if m % 2 else sqrt(s.count(l)+1)), s[:i]+(l,)+s[i:]
def omega(m, n):
    p = m-2; N = n-1; Lt = m*n*(n-1)//2; amp = {}
    for l1 in range(Lt+1):
        for l2 in range(Lt+1-l1):
            R = l1+l2-p
            if R >= 0: amp[l1, l2] = sum(comb(R, l1-i)*comb(p, i)*(-1)**(p-i) for i in range(p+1) if 0 <= l1-i <= R)*sqrt(f(l1)*f(l2)/(f(R)*f(p)*2.0**(R+p)))
    def states(k, L, mn):
        if k == 1:
            if L >= mn: yield (L,)
            return
        for a in range(mn, L//k+1):
            for r in states(k-1, L-a, a+(m % 2)): yield (a,)+r
    out = []
    for L in range(Lt+1):
        st = list(states(n, L, 0)); ix = {s: i for i, s in enumerate(st)}
        if not st: continue
        H = np.zeros((len(st), len(st)))
        for s, c in ix.items():          # V = (1/2) sum <ab|P|cd> a*_a a*_b a_d a_c, one operator after the other
            for l1 in set(s):
                f1, s1 = lower(s, l1, m)
                for l2 in set(s1):
                    f2, s2 = lower(s1, l2, m)
                    for b in range(l1+l2+1):
                        a = l1+l2-b; v = amp.get((a, b), 0)*amp.get((l1, l2), 0)
                        if v:
                            f3, s3 = lift(s2, b, m); f4, s4 = lift(s3, a, m) if f3 else (0, None)
                            if f4: H[ix[s4], c] += v*f1*f2*f3*f4/2
        out.append((L, np.linalg.eigvalsh((H+H.T)/2)[0], abs(H-H.T).max()))
    sym = max(o[2] for o in out); zero = [L for L, e, _ in out if e < 1e-9]
    return min(e/(Lt-L) for L, e, _ in out if L < Lt), zero == [Lt], sym
for m, top in ((2, 5), (3, 5)):
    for n in range(2, top+1):
        w, only, sym = omega(m, n); N = n-1; b = 2*(2*N-1)/((m-1)*N*(N+1))
        check(f"6 m={m} N={N}", only and sym < 1e-9 and 0 < w <= b+1e-12, f"omega_N = {w:.4f}, bound of Proposition 2.1 {b:.4f}; zero energy at no L below m N(N+1)/2: {only}")
print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT ok" if not bad else "RESULT FAILED")

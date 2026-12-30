"""usage: sample.py LOG_OF_EXACT. Sampling of the N-particle weight prod|x_i-x_j|^(2m) exp(-mN sum|x_i|^2) by independent Metropolis chains (floating point; no formula in common with exact.py).
a_j = E|gamma_j|^2, gamma_j = coefficient of s^j in prod(1-s x_i)^q; limit B_j = coefficient of x^j in (1-x)^(-q^2/m). q = m electron, q = 1 quasi-hole.
Errors are standard errors from the spread between chains. For m = 1 the exact values at finite N are known for every q (sum over partitions).
Also: the propagator averaged over angles with a Gaussian window of width W, and the size of the anisotropy sum S_r."""
import sys, time, resource, numpy as np
from math import comb
W = 0.3; J = 18; t0 = time.time()
def B(al, j):
    r = 1.0
    for i in range(j): r *= (al+i)/(i+1)
    return r
def exact_m1(q, N, j):           # m = 1: sum over partitions mu of j with at most q rows of s_mu(1^q)^2 prod(1-content/N)
    def parts(n, rows, mx):
        if n == 0: yield (); return
        if rows:
            for a in range(min(n, mx), 0, -1):
                for r in parts(n-a, rows-1, a): yield (a,)+r
    s = 0.0
    for mu in parts(j, q, j):
        v = list(mu)+[0]*(q-len(mu)); d = p = 1.0
        for i in range(q):
            for l in range(i+1, q): d *= (v[i]-v[l]+l-i)/(l-i)
            for c in range(v[i]): p *= 1-(c-i)/N
        s += d*d*p
    return s
def Srs(x, rr, N):
    d = x[:, :, None]-x[:, None, :]; i = np.arange(N); d[:, i, i] = 1; out = []
    for r in rr:
        v = np.conj(x)**(r-1); K = ((v[:, :, None]-v[:, None, :])/d).sum((1, 2)); inn = np.abs(x) <= 1
        kap = np.where(inn, np.conj(x)*v-np.conj(x)**r/r, v/x-1/(r*x**r)); out.append(np.abs(K-2*N*kap.sum(1)))
    return np.array(out).T
def run(m, N, ch, burn, sweeps, qs, seed):
    rng = np.random.default_rng(seed); k = m*N; st = 0.85/np.sqrt(k)
    x = np.sqrt(rng.random((ch, N)))*np.exp(2j*np.pi*rng.random((ch, N))); A = {q: np.zeros((ch, J+1)) for q in qs}; S = np.zeros((min(ch, 80), 3)); n = nS = 0
    for t in range(burn+sweeps):
        for i in range(N):
            y = x[:, i]+st*(rng.normal(size=ch)+1j*rng.normal(size=ch)); a = np.abs(x-x[:, i:i+1])**2; b = np.abs(x-y[:, None])**2; a[:, i] = b[:, i] = 1
            ok = np.log(rng.random(ch)) < m*(np.log(b).sum(1)-np.log(a).sum(1))-k*(np.abs(y)**2-np.abs(x[:, i])**2); x[ok, i] = y[ok]
        if t < burn or t % 5: continue
        P = [None]+[(x**r).sum(1) for r in range(1, J+1)]; n += 1
        for q in qs:
            g = [np.ones(ch, complex)]
            for j in range(1, J+1): g.append(-q/j*sum(P[r]*g[j-r] for r in range(1, j+1)))
            A[q] += np.abs(np.array(g).T)**2
        if n % 25 == 1: S += Srs(x[:len(S)], (2, 3, 5), N); nS += 1
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 270e6: print("memory"); sys.exit(3)
    print(f"m={m} N={N}: {ch} independent chains, {n} records each, {time.time()-t0:.0f} s")
    if N > 6: print("   mean |S_r|/sqrt(N), r=2,3,5:", " ".join(f"{v:.2f}" for v in (S/nS).mean(0)/N**.5), " and |S_r|/N:", " ".join(f"{v:.3f}" for v in (S/nS).mean(0)/N))
    return {q: A[q]/n for q in qs}
worst = 0.0; fail = 0
def show(m, N, q, a, ref=None):
    global worst, fail
    mu, er = a.mean(0), a.std(0, ddof=1)/len(a)**.5; al = q*q/m
    print(f"   q={q} a_j/B_j j=1..8:", " ".join(f"{mu[j]/B(al, j):.4f}({er[j]/B(al, j):.4f})" for j in range(1, 9)))
    if ref:
        z = [(mu[j]-ref[j])/er[j] for j in range(1, 7)]; w = max(map(abs, z)); worst = max(worst, w); fail += w > 4
        print("      exact at this N:   ", " ".join(f"{ref[j]/B(al, j):.4f}" for j in range(1, 7)), " largest deviation %.1f standard errors" % w)
    if q == m > 1:
        ph = np.arange(17)*np.pi/16; w = np.exp(1j*np.outer(ph, np.arange(J+1)))*np.exp(-(W*np.arange(J+1))**2/2); g = a@w.T; gm = g.mean(0)
        dev = np.abs(g-gm).std(0, ddof=1)/len(a)**.5; print(f"PROP {m} {N} "+" ".join(f"{abs(u):.4f}:{e:.4f}" for u, e in zip(gm, dev)))
    return mu, er
ex = {}                          # exact values at N = 6, read from the log of exact.py
for l in open(sys.argv[1]):
    w = l.split()
    if l.startswith("DATA") and w[2] == "6": ex[int(w[1])] = [float(v) for v in w[3:]]
A = run(1, 20, 3000, 150, 500, (1, 2), 1)
for q in (1, 2): mu1 = show(1, 20, q, A[q], [exact_m1(q, 20, j) for j in range(7)])
z = abs(mu1[0][2]-B(1.0, 2))/mu1[1][2]; print("CONTROL exponent 1 instead of 4 for m=1, q=2, j=2: off by %.0f standard errors" % z); fail += z < 10
for m in (2, 3):
    A = run(m, 6, 8000, 150, 700, (m,), 10+m); show(m, 6, m, A[m], ex[m])
for m, N, ch, sw in ((2, 20, 1500, 1000), (3, 20, 1500, 1000), (2, 60, 500, 1100), (3, 60, 500, 1100)):
    A = run(m, N, ch, 300, sw, (m, 1), 100*m+N)
    for q in (m, 1): show(m, N, q, A[q])
print("LIMIT values |average of (1-e^(i phi))^(-m)|, phi = pi i/16:")
for m in (2, 3):
    ph = np.arange(17)*np.pi/16; j = np.arange(80); b = np.array([comb(m+i-1, i) for i in range(80)], float)
    print(f"PROPLIM {m} "+" ".join(f"{abs(v):.4f}" for v in (np.exp(1j*np.outer(ph, j))*np.exp(-(W*j)**2/2))@b))
print("largest deviation from exact values %.1f standard errors; peak MB %d" % (worst, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT ok" if not fail else "RESULT FAILED")

"""usage: sample.py LOG_OF_EXACT SECONDS_PER_CURVE [SEED]. Sampling of |Laughlin state with one hole at 0|^2, weight prod|z_i-z_j|^(2m) prod|z_i|^2 exp(-sum|z_i|^2), by independent Metropolis chains.
Estimator: Z(a,0) = sum_k c_k |a|^(2k), c_k = E|e_(N-k)(z)|^2, e = elementary symmetric polynomials: the mean over the angle of a is exact. All standard errors come from the spread
between independent chains (jackknife over groups of chains), so correlations in time do not make them too small. Floating point, statistical; it proves nothing about large N."""
import sys, time, resource, numpy as np
GR = 25; SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 0
def run(m, N, ch, burn, secs, seed, every=2):
    rng = np.random.default_rng([SEED, seed]); st = .62*np.sqrt(m); R = np.sqrt(m*N); sc = .6*R; t0 = time.time()
    z = R*np.sqrt(rng.random((ch, N)))*np.exp(2j*np.pi*rng.random((ch, N))); C = np.zeros((ch, N+1)); n = 0; acc = 0; t = 0
    while t < burn or time.time()-t0 < secs or n < 1000:
        for i in range(N):
            w = z[:, i]+st*(rng.normal(size=ch)+1j*rng.normal(size=ch)); a = z-z[:, i:i+1]; b = z-w[:, None]; q = b.real**2+b.imag**2; p = a.real**2+a.imag**2; q[:, i] = p[:, i] = 1
            aw, az = np.abs(w)**2, np.abs(z[:, i])**2; q /= p; ok = np.log(rng.random(ch)) < m*np.log(q.prod(1))+np.log(aw/az)-aw+az; z[ok, i] = w[ok]; acc += ok.mean()
        t += 1
        if t <= burn or t % every: continue
        e = np.zeros((ch, N+1), complex); e[:, 0] = 1
        for i in range(N): e[:, 1:i+2] = e[:, 1:i+2]*(z[:, i:i+1]/sc)+e[:, :i+1]; e[:, 0] *= z[:, i]/sc
        # after the loop e[:,k] = coefficient of (-a/sc)^k ... built as e_k-shifted products: e[:,k] = e_(N-k)(z/sc)
        C += e.real**2+e.imag**2; n += 1
    return C/n, sc, acc/t/N, n
def jack(C, F):                   # F of the mean over all chains, error from groups of chains
    G = C.reshape(GR, -1, C.shape[1]).mean(1); T = G.sum(0); X = np.array([F((T-g)/(GR-1)) for g in G]); return F(T/GR), np.sqrt((GR-1)/GR*((X-X.mean(0))**2).sum(0))
bad = 0; data = {}
for l in open(sys.argv[1]):
    if l.startswith('DATA'): w = l.split(); data[int(w[1]), int(w[2])] = np.array([float(x) for x in w[3:]])
print("tests against exact values c_k/c_0, k = 1..N, in units of the standard error")
for N, m in ((4, 2), (4, 3), (5, 2)):
    C, sc, ac, n = run(m, N, 1000, 60, 6, 10*N+m); v, e = jack(C, lambda c: c[1:]/c[0]*sc**(-2.0*np.arange(1, N+1))); d = (v-data[N, m][1:])/e
    ok = np.abs(d).max() < 4.5; bad += not ok; print("%s N %d m %d deviations %s, relative errors %s" % ("ok  " if ok else "FAIL", N, m, np.round(d, 1), np.round(e/v, 4)))
    if N == 4: d = (v-data[4, 5-m][1:])/e; ok = np.abs(d).max() < 4.5; bad += ok; print("CONTROL the same sample against the exact values for the other m: %s" % ("ACCEPTED" if ok else "refused"))
r = np.arange(.25, 6.01, .25); ref = np.array([3, 3.5, 4, 4.5])
def curves(m, N, sc, ex):
    k = np.arange(N+1)
    def L(c, x): return np.log((c*(x[:, None]/sc)**(2*k)).sum(1))-x**2/m+ex*np.log(x)
    def th(c, x): w = c*(x[:, None]/sc)**(2*k); return -m/2*((2*k*w).sum(1)/w.sum(1)-2*x**2/m)      # phase of one circle / (2 pi/m)
    return lambda c: np.concatenate([np.exp(L(c, r)-L(c, ref).mean()), th(c, r), 1-m/2*(L(c, 1.5*r[:16])-L(c, r[:16]))/np.log(1.5)+m*ex/2-1])
for m, N in ((2, 60), (3, 60)):
    C, sc, ac, n = run(m, N, 400, 250, float(sys.argv[2]), 100+m); v, e = jack(C, curves(m, N, sc, 2/m)); K = len(r)
    print("CURVE m %d N %d chains 400 measurements per chain %d acceptance %.2f; radius of the droplet %.1f" % (m, N, n, ac, np.sqrt(m*N)))
    print("   r    g r^(2/m)  error  | one circle, phase/(2 pi/m)  error | mean over radii [r,1.5r]  error")
    for i in range(K): print("G %d %.2f  %.4f %.4f   %.4f %.4f   %s" % (m, r[i], v[i], e[i], v[K+i], e[K+i], "%.4f %.4f" % (v[2*K+i], e[2*K+i]) if i < 16 else "- -"))
    s = (r >= 2.5); dev = np.abs(v[:K]-1)[s]; ok = dev.max() < .03; bad += not ok; print("%s |g r^(2/m) - 1| < .03 for 2.5 <= r <= 6: largest %.4f" % ("ok  " if ok else "FAIL", dev.max()))
    v0, e0 = jack(C, curves(m, N, sc, 0)); dev = np.abs(v0[:K]-1)[s]; ok = dev.max() < .03; bad += ok; print("CONTROL exponent 0 instead of 2/m: %s, largest deviation %.3f" % ("ACCEPTED" if ok else "refused", dev.max()))
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10); print("peak memory %.0f MB" % mb); print("RESULT ok" if not bad else "RESULT FAILED %d" % bad); sys.exit(int(bad > 0))

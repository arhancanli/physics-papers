"""usage: mobile.py LOG_OF_SAMPLE SECONDS. Second estimator, no formula in common with sample.py: the second hole a moves. Weight prod|z_i-z_j|^(2m) prod|z_i-a|^2 |z_i|^2 exp(-sum|z_i|^2) |a|^(2/m) exp(-|a|^2/m), |a| < 6.5.
The density of a per area is then proportional to g(r) r^(2/m) at finite N. Independent chains, error from the spread between groups of chains; compared with sample.py, bin by bin."""
import sys, time, resource, numpy as np
GR = 25; A = 6.5; ed = np.linspace(0, A, 14); N = 60; secs = float(sys.argv[2]); bad = 0
def run(m, ch, seed):
    rng = np.random.default_rng(seed); s = .8*np.sqrt(m); R = np.sqrt(m*N); x = R*np.sqrt(rng.random((ch, N))); f = 2*np.pi*rng.random((ch, N)); x, y = x*np.cos(f), x*np.sin(f)
    ax, ay = 3+rng.normal(size=ch), rng.normal(size=ch); H = np.zeros((ch, len(ed)-1)); t0 = time.time(); t = 0; burn = 250; row = np.arange(ch)
    while t < burn or time.time()-t0 < secs:
        for i in rng.permutation(N):
            X = x[:, i]+s*(2*rng.random(ch)-1)*1.1; Y = y[:, i]+s*(2*rng.random(ch)-1)*1.1
            n = (x-X[:, None])**2+(y-Y[:, None])**2; o = (x-x[:, i:i+1])**2+(y-y[:, i:i+1])**2; n[:, i] = o[:, i] = 1
            l = m*np.log((n/o).prod(1))+np.log(((X-ax)**2+(Y-ay)**2)*(X*X+Y*Y)/(((x[:, i]-ax)**2+(y[:, i]-ay)**2)*(x[:, i]**2+y[:, i]**2)))-X*X-Y*Y+x[:, i]**2+y[:, i]**2
            ok = np.log(rng.random(ch)) < l; x[ok, i] = X[ok]; y[ok, i] = Y[ok]
            if i % 8 == 0:
                X = ax+1.5*(2*rng.random(ch)-1); Y = ay+1.5*(2*rng.random(ch)-1); q, p = X*X+Y*Y, ax*ax+ay*ay
                l = -(q-p)/m+np.log(q/p)/m+np.log((((x-X[:, None])**2+(y-Y[:, None])**2)/((x-ax[:, None])**2+(y-ay[:, None])**2)).prod(1)); ok = (q < A*A) & (np.log(rng.random(ch)) < l); ax[ok] = X[ok]; ay[ok] = Y[ok]
                if t >= burn: H[row, np.minimum((np.sqrt(ax*ax+ay*ay)/A*(len(ed)-1)).astype(int), len(ed)-2)] += 1
        t += 1
    return H, t-burn
S = {2: [], 3: []}
for l in open(sys.argv[1]):
    if l.startswith('G '): w = l.split(); S[int(w[1])].append([float(x) for x in w[2:5]])
S = {m: np.array(v) for m, v in S.items()}; ar = np.pi*np.diff(ed**2); mid = (ed[1:]+ed[:-1])/2; use = (ed[1:] <= 6.0)
def model(m):                      # mean of the curve of sample.py over the rings
    q = np.linspace(0, 6, 1201); x, y = S[m][:, 0], S[m][:, 1]; w = S[m][:, 2]
    j = np.clip(((q-x[0])/(x[1]-x[0])).astype(int)-1, 0, len(x)-4); c = sum(y[j+i]*np.prod([(q-x[j+l])/(x[j+i]-x[j+l]) for l in range(4) if l != i], 0) for i in range(4))   # cubic interpolation
    return np.array([(c*q)[(q >= a) & (q <= b)].sum()/q[(q >= a) & (q <= b)].sum() for a, b in zip(ed[:-1][use], ed[1:][use])]), np.interp(mid[use], S[m][:, 0], w)
Q = {}
for m in (2, 3):
    H, n = run(m, 400, 200+m); G = H.reshape(GR, -1, H.shape[1]).sum(1); mo, me = model(m); sel = mid[use] >= 1.0
    def F(h): d = (h/ar)[use]; return d/(d[sel]*ar[use][sel]).sum()*(mo[sel]*ar[use][sel]).sum()
    X = np.array([F(G.sum(0)-g) for g in G]); v = F(G.sum(0)); e = np.sqrt((GR-1)/GR*((X-X.mean(0))**2).sum(0)); Q[m] = v, e
    print("m %d N %d sweeps per chain %d" % (m, N, n))
    for i in range(use.sum()): print("H %d %.2f  mobile %.4f %.4f   sample.py, mean over the ring %.4f %.4f" % (m, mid[i], v[i], e[i], mo[i], me[i]))
    d = ((v-mo)/np.hypot(e, me))[sel]; ok = np.abs(d).max() < 4.5; bad += not ok; print("%s largest deviation for r > 1: %.1f combined errors; root mean square %.1f" % ("ok  " if ok else "FAIL", np.abs(d).max(), np.sqrt((d*d).mean())))
for m in (2, 3):
    v, e = Q[m]; mo, me = model(5-m); sel = mid[use] >= .7; d = ((v-mo)/np.hypot(e, me))[sel]; ok = np.abs(d).max() < 4.5; bad += ok; print("CONTROL mobile hole for m = %d against the curve of m = %d: %s (%.1f)" % (m, 5-m, "ACCEPTED" if ok else "refused", np.abs(d).max()))
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10); print("peak memory %.0f MB" % mb); print("RESULT ok" if not bad else "RESULT FAILED %d" % bad); sys.exit(int(bad > 0))

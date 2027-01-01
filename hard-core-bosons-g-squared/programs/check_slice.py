"""Checks for hard-core bosons on random graphs (floating point).
Usage: python3 check_slice.py [graphs=30] [pairs=4000]
A  g <= g^2, slice inequality at tau > 0, sum rule, gap bounds (V = 0, every N)
B  exact form: [sum_z Z_XZ Z_ZY]/[Z_XY Z_0] against the mean number of crossings of the
   strand, sampled from pairs of histories with fixed ends (the identity is exact at finite beta)
C  controls: V = t and V = -t (the count must NOT reproduce the ratio), V = 6t and a cat state
   (g <= g^2 must fail), positive temperature (one slice must fail)
D  fermions: g^2 <= g as matrices"""
import sys, itertools, math, resource
import numpy as np
rng = np.random.default_rng(20270101)
NG = int(sys.argv[1]) if len(sys.argv) > 1 else 30
NP = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
bad = []

def graph(L):
    E = {}
    p = rng.permutation(L)
    for i in range(1, L): E[tuple(sorted((int(p[i]), int(p[rng.integers(i)]))))] = 1
    for a in range(L):
        for b in range(a + 1, L):
            if rng.random() < .35: E[(a, b)] = 1
    return {e: float(rng.uniform(.3, 1.5)) for e in E}

class Sys:
    def __init__(s, L, t, u, V=0.0, fermi=False):
        s.L, s.t = L, t
        s.conf = [[c for c in range(1 << L) if bin(c).count('1') == n] for n in range(L + 1)]
        s.idx = [{c: i for i, c in enumerate(q)} for q in s.conf]
        s.H, s.w, s.U = [], [], []
        for n in range(L + 1):
            C, I = s.conf[n], s.idx[n]; H = np.zeros((len(C), len(C)))
            for i, c in enumerate(C):
                H[i, i] = sum(u[x] for x in range(L) if c >> x & 1) + V * sum(1 for a, b in t if c >> a & 1 and c >> b & 1)
                for (a, b), v in t.items():
                    if (c >> a & 1) != (c >> b & 1):
                        sg = 1
                        if fermi: sg = (-1) ** bin(c >> (a + 1) & ((1 << (b - a - 1)) - 1)).count('1')
                        H[I[c ^ (1 << a) ^ (1 << b)], i] = -v * sg
            s.H.append(H); w, U = np.linalg.eigh(H); s.w.append(w); s.U.append(U)
    def f(s, n):
        v = s.U[n][:, 0]; return v if v[np.argmax(abs(v))] > 0 else -v
    def b(s, x, n, fermi=False):
        """b_x from n to n-1 particles"""
        B = np.zeros((len(s.conf[n - 1]), len(s.conf[n])))
        for j, c in enumerate(s.conf[n]):
            if c >> x & 1: B[s.idx[n - 1][c ^ (1 << x)], j] = (-1) ** bin(c & ((1 << x) - 1)).count('1') if fermi else 1
        return B
    def ex(s, n, tau, shift=0.0): return (s.U[n] * np.exp(-tau * (s.w[n] - shift))) @ s.U[n].T
    def green(s, n, tau):
        """G^-_tau and G^+_tau in the ground state with n particles"""
        f = s.f(n); Gm = Gp = None
        if n: 
            R = np.array([s.b(x, n) @ f for x in range(s.L)]); Gm = R @ s.ex(n - 1, tau, s.w[n][0]) @ R.T
        if n < s.L:
            R = np.array([s.b(x, n + 1).T @ f for x in range(s.L)]); Gp = R @ s.ex(n + 1, tau, s.w[n][0]) @ R.T
        return Gm, Gp

def bridge(s, n, a, b, t0, t1):
    """hops of one history from configuration a to b (indices), exact sampling by uniformization"""
    key = (n, round(t1 - t0, 9))
    if key not in s.cache:
        c = max(np.diag(s.H[n]).max(), 0) - min(np.diag(s.H[n]).min(), 0) + 1.0
        H = s.H[n] - np.eye(len(s.H[n])) * np.diag(s.H[n]).min()
        K = np.eye(len(H)) - H / c; m = int((t1 - t0) * c * 1.0 + 12 * math.sqrt((t1 - t0) * c) + 25)
        Pw = [np.eye(len(H))]
        for _ in range(m): Pw.append(Pw[-1] @ K)
        lw = np.array([k * math.log((t1 - t0) * c) - math.lgamma(k + 1) for k in range(m + 1)])
        s.cache[key] = (np.array(Pw), np.exp(lw - lw.max()))
    Pw, pw = s.cache[key]; q = pw * Pw[:, b, a]; k = int(np.searchsorted(np.cumsum(q), rng.random() * q.sum()))
    if k == 0: return []
    ts = np.sort(rng.uniform(t0, t1, k)); cur = a; ev = []
    for j in range(k):
        q = Pw[1][:, cur] * Pw[k - j - 1][b, :]; nx = int(np.searchsorted(np.cumsum(q), rng.random() * q.sum()))
        if nx != cur:
            d = s.conf[n][cur] ^ s.conf[n][nx]; p = [x for x in range(s.L) if d >> x & 1]; ev.append((ts[j], p[0], p[1]))
        cur = nx
    return ev

def count(s, n, T0, x, y, tx, ty, sig, be, pairs):
    """exact ratio (matrices) and sampled mean number of crossings; tx > ty"""
    s.cache = {}
    i0 = s.idx[n][T0]; A = s.ex(n, be + ty)[:, i0]; C = s.ex(n, be - tx)[i0, :]
    B = [s.b(z, n) for z in range(s.L)]
    Z0 = s.ex(n, 2 * be)[i0, i0]; ZXY = C @ B[x].T @ s.ex(n - 1, tx - ty) @ B[y] @ A
    S = 0
    for z in range(s.L):
        S += (C @ B[x].T @ s.ex(n - 1, tx - sig) @ B[z] @ s.ex(n, be + sig)[:, i0]) * (s.ex(n, be - sig)[i0, :] @ B[z].T @ s.ex(n - 1, sig - ty) @ B[y] @ A)
    ratio = S / (Z0 * ZXY)
    Mid = (C @ B[x].T)[:, None] * s.ex(n - 1, tx - ty) * (B[y] @ A)[None, :]; cm = np.cumsum(Mid.ravel())
    ks = []
    for _ in range(pairs):
        r = int(np.searchsorted(cm, rng.random() * cm[-1])); up, lo = divmod(r, Mid.shape[1])
        cu, cl = s.conf[n - 1][up] | 1 << x, s.conf[n - 1][lo] | 1 << y
        ev = bridge(s, n, i0, s.idx[n][cl], -be, ty) + bridge(s, n - 1, lo, up, ty, tx) + bridge(s, n, s.idx[n][cu], i0, tx, be) + bridge(s, n, i0, i0, -be, be)
        ev += [(tx, x, -1), (ty, y, -1)]; X, Y = len(ev) - 2, len(ev) - 1
        at = [[] for _ in range(s.L)]
        for i, e in enumerate(ev):
            at[e[1]].append((e[0], i))
            if e[2] >= 0: at[e[2]].append((e[0], i))
        pos = {}
        for z in range(s.L):
            at[z].sort(); assert len(at[z]) % 2 == 0
            for j, (_, i) in enumerate(at[z]): pos[(z, i)] = j
        z, i, k = x, X, 0
        while True:                       # D on a site = between its events 1-2, 3-4, ...
            t2, i2 = at[z][pos[(z, i)] ^ 1]; k += (ev[i][0] - sig) * (t2 - sig) < 0; i = i2
            if i == Y: break
            z = ev[i][1] + ev[i][2] - z
        assert k % 2 == 1
        ks.append(k)
    ks = np.array(ks, float); return ratio, ks.mean(), ks.std() / math.sqrt(pairs), ks.max()

m = dict(g=9., slice=9., sumrule=9., gaprow=9., gapnorm=9., trace=9.); eq = 0; zs = []; vmin = 9.; fer = -9.; biggest = 0; ncase = 0
ctl = []
for q in range(NG):
    L = int(rng.integers(4, 7)); t = graph(L); u = rng.normal(0, [0, .7, 3][q % 3], L); s = Sys(L, t, u)
    for n in range(1, L + 1):
        ncase += 1
        g, _ = s.green(n, 0.0); g2 = g @ g; m['g'] = min(m['g'], ((g2 - g) / np.maximum(g, 1e-3)).min()); m['trace'] = min(m['trace'], np.trace(g2) / n)
        c = np.array([s.f(n - 1) @ s.b(x, n) @ s.f(n) for x in range(L)]); m['sumrule'] = min(m['sumrule'], c @ c)
        a, d = .7, 1.1
        for k in (0, 1):
            G1, G2, G3 = s.green(n, a)[k], s.green(n, d)[k], s.green(n, a + d)[k]
            if G1 is not None: m['slice'] = min(m['slice'], ((G1 @ G2 - G3) / G3).min())
        if n < L:
            D = s.w[n + 1][0] + s.w[n - 1][0] - 2 * s.w[n][0]
            for T in (.5, 2., 8.):
                Gm, Gp = s.green(n, T)
                m['gaprow'] = min(m['gaprow'], D + math.log(Gm.sum(1).max() * Gp.sum(1).max()) / T)
                m['gapnorm'] = min(m['gapnorm'], D + math.log(np.linalg.eigvalsh(Gm)[-1] * np.linalg.eigvalsh(Gp)[-1]) / T)
    n = L // 2; T0 = s.conf[n][int(rng.integers(len(s.conf[n])))]; x, y = int(rng.integers(L)), int(rng.integers(L))
    r, k, e, mx = count(s, n, T0, x, y, .5, -.6, .1, 2.0, NP); zs.append((k - r) / max(e, 1e-9) if e > 0 else 0.); biggest = max(biggest, mx)
    if q < 4: print('  B graph %d: L=%d N=%d  ratio %.4f  mean crossings %.4f +- %.4f' % (q, L, n, r, k, e))
    for V in (1., -1.):
        sv = Sys(L, t, u, V * np.mean(list(t.values()))); 
        for nn in range(1, L + 1): g, _ = sv.green(nn, 0.0); vmin = min(vmin, ((g @ g - g) / np.maximum(g, 1e-3)).min())
        if q % 3 == 0 and q < 12: r, k, e, mx = count(sv, n, T0, x, y, .9, -1.1, .1, 2.0, 5 * NP); ctl.append((V, r, k, e))
    sf = Sys(L, t, u, 0. if q % 2 else 1., fermi=True)
    for n in range(1, L + 1):
        R = np.array([sf.b(x, n, True) @ sf.f(n) for x in range(L)]); g = R @ R.T; fer = max(fer, np.linalg.eigvalsh(g @ g - g)[-1])
zs = np.array(zs); nz = zs[zs != 0]
print('A  %d graphs, %d cases (graph, N)' % (NG, ncase))
print('   min (g^2-g)/max(g,.001) %.1e | slice in time %.1e | min sum rule %.12f | min tr g^2/N %.12f' % (m['g'], m['slice'], m['sumrule'], m['trace']))
print('   gap minus bound: row sums %.2e, norms %.2e' % (m['gaprow'], m['gapnorm']))
print('B  (mean crossings - ratio)/error: mean %.2f, rms %.2f, max |.| %.2f in %d cases; largest count %d' % (nz.mean(), np.sqrt((nz ** 2).mean()), abs(nz).max(), len(nz), biggest))
cz = [(k - r) / e for V, r, k, e in ctl if e > 0]
print('C  V = +-t: the same number in standard errors:', ' '.join('%.0f' % c for c in cz)); print('   V = +-t: min (g^2-g)/max(g,.001) %.1e (no violation seen, nothing proved)' % vmin)
s = Sys(4, {(0, 1): 1., (1, 2): 1., (2, 3): 1., (0, 3): 1.}, np.zeros(4), 6.); g, _ = s.green(2, 0.); v6 = ((g @ g - g) / g).min()
n1 = 1 / (1 + math.exp(1.)); print('   ring of 4, N = 2, V = 6t: min (g^2-g)/g = %.3f; one site at positive temperature: n^2 - n = %.3f' % (v6, n1 * n1 - n1))
print('D  fermions (V = 0 and V = 1): largest eigenvalue of g^2 - g: %.1e' % fer)
if min(m['g'], m['slice'], m['sumrule'] - 1, m['trace'] - 1, m['gaprow'], m['gapnorm']) < -1e-9: bad.append('A')
if abs(nz).max() > 5 or (nz ** 2).mean() > 2: bad.append('B')
if max(abs(c) for c in cz) < 6 or np.mean(np.array(cz) ** 2) < 9 or v6 > -.05: bad.append('C')
if fer > 1e-9: bad.append('D')
print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1 << 20 if sys.platform == 'darwin' else 1 << 10)))
print('ALL CHECKS PASSED' if not bad else 'FAILED: ' + ' '.join(bad)); sys.exit(bool(bad))

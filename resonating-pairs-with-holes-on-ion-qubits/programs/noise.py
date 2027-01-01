"""noise.py CLUSTER DOPING SHOTS SEED P2 PM PR [G EPS]: what is left of every signal; all gates, all errors at once, the 2N/3 further CNOT of the pair setting included."""
import os, sys, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import *
def main(key, dl, n, seed, p2, pm, pr, G=0, eps=0.):
    T = Kagome(key); N = T.N; y = find_y(T, dl); rng = np.random.default_rng(seed); t0 = time.time(); R = []; Gs = []; M = {}; kind = []
    def add(k, v): M.setdefault(k, []).append(np.atleast_1d(v))
    for r in range(3):
        P = Paths(T, y, r, eps); P.noise(n // 3, rng, p2, pm, pr); B = P.draw(rng); A = P.amp(B)
        if p2 == pm == eps == 0 and r == 0:
            B0 = B.copy()
            for x in range(N):
                if x % 3: B0[2 * N + x] ^= B0[x]
            f = amp(T, P.w, *(B0[q * N:q * N + N] for q in (0, 2, 1))); q = A / f; print(f"N {N}: amplitude of the circuit / formula on {n//3} drawn patterns: {q.min():.10f} .. {q.max():.10f}, distinct patterns {len(np.unique(B, axis=1).T)}"); assert abs(abs(q).max() - 1) < 1e-9 and abs(q.max() - q.min()) < 1e-9
        v, kk, g = P.pairs(B, A, G, np.random.default_rng(100 + r)); add("A", v.mean(0)); add("A up", v[kk == 0].mean(0)); add("A down", v[kk == 1].mean(0)); add("errors Q", P.ner)
        if G: add("G", g.mean(0))
    P = Paths(T, y, None, eps); P.noise(n, rng, p2, pm, pr); B = P.draw(rng); A = P.amp(B); no, d, s = (B[q * N:q * N + N] for q in range(3)); add("errors Z", P.ner)
    g = gweights(T, P.w, no, s); one = np.ones(n, np.uint8); W = np.array([P.ratio(B, A, [(N + x, one) for x in h] + [(3 * N + x, s[x]) for x in h], g[i] != 0) for i, h in enumerate(T.hexa)])
    add("W", (W * g).sum(0)); add("sum g^2", (g ** 2).sum(0)); add("density", (1 - no.astype(float)).mean(0)); add("empty bonds", sum((no[x] | no[z]) == 0 for x, z, k in T.bonds) * 1.)
    sz = no * (.5 - s); add("far spins", sum(((sz[a::3].sum(0)) ** 2 - (sz[a::3] ** 2).sum(0)) / 2 for a in range(3))); add("S.S neighbours", 3 * np.mean([sz[x] * sz[z] for x, z, k in T.bonds], 0))
    u = no ^ d; par = np.array([(u if k == 0 else d)[list(t)].sum(0) % 2 == 0 for k, t in T.tri[1:]]); add("label checks", par.mean(0))
    print(f"N {N} ({key}) doping {dl} y {y:.4f} p2 {p2} pm {pm} pr {pr} eps {eps}: gates {P.two} (+{2*N//3}), layers {P.L}; " + "; ".join(f"{k} {np.concatenate(v).mean():.4f}+-{np.concatenate(v).std()/len(np.concatenate(v))**.5:.4f} (sd {np.concatenate(v).std():.2f})" for k, v in M.items()) + f"; s {time.time()-t0:.0f} MB {peak():.0f}", flush=True)
if __name__ == "__main__": a = sys.argv; main(int(a[1]), float(a[2]), int(a[3]), int(a[4]), *(float(x) for x in a[5:8]), int(a[8]) if len(a) > 8 else 0, float(a[9]) if len(a) > 9 else 0.)

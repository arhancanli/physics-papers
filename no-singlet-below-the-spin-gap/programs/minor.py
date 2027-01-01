# Floating-point test of Lemma 2: the two inequalities for 2 x 2 blocks of exp(-tH), spins 1/2. Independent code (bit strings). usage: minor.py [CASES] [SEED]
import sys, itertools, numpy as np
nc = int(sys.argv[1]) if len(sys.argv) > 1 else 200; g = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
def run(z):
    n = int(g.integers(2, 6)); N = 1 << n; H = np.zeros((N, N)); f = g.normal(0, 1, n); best = 0.
    for x, y in itertools.combinations(range(n), 2):
        P = np.exp(g.normal())*(y == x+1 or g.random() < .6); Z = z*P*(g.uniform(-1, 1) if g.random() < .5 else g.choice([-1, 1]))
        for A in range(N):
            a, b = A >> x & 1, A >> y & 1; H[A, A] += Z/4*(1 if a == b else -1)
            if a != b: H[A ^ (1 << x) ^ (1 << y), A] -= P/2
    for A in range(N): H[A, A] += sum(f[x]*(A >> x & 1) for x in range(n))
    e, V = np.linalg.eigh(H); t = np.exp(g.uniform(-2, 1.5)); D = (V*np.exp(-t*(e-e[0])))@V.T
    for i, j in itertools.combinations(range(n), 2):
        for I in range(N):
            if I >> i & 1 or I >> j & 1: continue
            a, b = I | 1 << i, I | 1 << j; p = D[I, I]*D[a | b, a | b]; q = D[a, a]*D[b, b]; w = D[a, b]**2
            if q < 1e-12: continue
            best = max(best, p/(4*q), (q-w)/(2*np.sqrt(p*q)+1e-13))
    return best
r = [run(1.) for _ in range(nc)]; c = [run(3.) for _ in range(nc)]; k = sum(x > 1+1e-6 for x in c)
ok = max(r) <= 1+1e-6 and k > 0
print(f"Lemma 2, {nc} random cases: largest ratio {max(r):.7f} (must be <= 1); control |Z| up to 3P: {k} of {nc} above 1, largest {max(c):.3f}; {'ALL CHECKS PASSED' if ok else 'FAILED'}"); sys.exit(not ok)

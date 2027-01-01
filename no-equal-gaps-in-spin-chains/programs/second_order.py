# Floating point check of sections 3 and 4 (not part of the proof), from the definitions:
#  (1) the closed form of the levels at g=0 against a full diagonalisation;  (2) Lemma 1: <T|V|X> != 0 exactly when the sums agree;
#  (3) every free coincidence E_a+E_d = E_b+E_c (all of them, N=5 and 7) gets a non-zero g^2 term.
# For each X the g^2 term is sum_T |V_XT|^2/(E_X-E_T).  A linear form is stored by the class of proportional forms; W[X,class] is its coefficient.
import sys, resource, itertools, numpy as np
from collections import defaultdict
def setup(p):
    z = np.exp(2j*np.pi/p); sets = [tuple(j for j in range(p) if s >> j & 1) for s in range(2**p)]; sg = lambda S: 1 if len(S) % 2 else -1
    bym = defaultdict(list); [bym[len(S)].append(i) for i, S in enumerate(sets)]; amp = {}
    for m in range(p+1):                                              # amplitudes psi_S(x_1<..<x_m), rows S, columns position sets
        X = np.array([sets[i] for i in bym[m]], dtype=int).reshape(len(bym[m]), m); s = 1 if m % 2 else -1
        M = (s*z**X[:, None, :, None])**X[None, :, None, :]; amp[m] = np.linalg.det(M)*p**(-m/2) if m else np.ones((1, 1), complex)
    cls = {}; W = defaultdict(float); worst0, least = 0, 9
    for m in range(1, p+1):                                           # X has m, T has m-1 particles
        A, B = amp[m], amp[m-1]; pos = {i: k for k, i in enumerate(bym[m-1])}; V = np.zeros((len(A), len(B)), complex)
        for c, i in enumerate(bym[m]):
            for x in sets[i]: V += np.outer(A[:, c], B[:, pos[i ^ (1 << x)]].conj())
        V2 = np.abs(V)**2
        for a, i in enumerate(bym[m]):
            for b, k in enumerate(bym[m-1]):
                same = (sum(sets[i]) - sum(sets[k])) % p == 0
                if same: least = min(least, V2[a, b])
                else: worst0 = max(worst0, V2[a, b]); continue
                f = np.array([sg(sets[i])*((i >> j & 1) + (k >> j & 1)) for j in range(p)])
                key = tuple(f - f[0]); c = cls.setdefault(key, len(cls))   # E_X-E_T = -2h + form(f);  E_T-E_X = -(the same)
                W[i, c] += V2[a, b]; W[k, c] -= V2[a, b]
    D = np.zeros((2**p, len(cls)))
    for (i, c), v in W.items(): D[i, c] = v
    return sets, sg, D, worst0, least
def free_check(p):
    import importlib.util, os
    sp = importlib.util.spec_from_file_location("e", os.path.join(os.path.dirname(os.path.abspath(__file__)), "enclosure.py")); e = importlib.util.module_from_spec(sp); sp.loader.exec_module(e)
    J, D, h = 3, 2, 1; E = np.linalg.eigvalsh(e.ring(p, e.family(J, D, h, 0))); z = np.exp(2j*np.pi/p); F = []
    for s in range(2**p):
        S = [j for j in range(p) if s >> j & 1]; G = sum(z**j for j in S); F.append(h*p - 2*h*len(S) + 2*((2*(J+1j*D))*(1 if len(S) % 2 else -1)*np.conj(G)).real)
    return np.abs(np.sort(F) - E).max()
if __name__ == "__main__":
    bad = 0
    for p in (5, 7):
        sets, sg, D, w0, lo = setup(p); n = 2**p; g = defaultdict(list)
        ind = np.array([[sg(S)*(j in S) for j in range(p)] for S in sets]); size = np.array([len(S) for S in sets])
        I, K = np.triu_indices(n); f = ind[I] + ind[K]; key = (f - f[:, :1]) @ (9**np.arange(p)) * 100 + size[I] + size[K]; o = np.argsort(key, kind="stable"); ks = key[o]
        cut = np.r_[0, np.nonzero(np.diff(ks))[0]+1, len(ks)]; total = tested = zero = 0; small = 9
        runs = [(cut[i], cut[i+1]) for i in range(len(cut)-1) if cut[i+1]-cut[i] > 1]; total = sum((b-a)*(b-a-1)//2 for a, b in runs)
        for a, b in runs:
            idx = o[a:b]; S2 = D[I[idx]] + D[K[idx]]
            for i in range(len(idx)-1):
                d = np.abs(S2[i+1:] - S2[i]).max(1); tested += len(d); small = min(small, d.min()); zero += int((d < 1e-9).sum())
        bad += zero
        print("N=%2d levels at g=0 against diagonalisation: %s; <T|V|X>: largest |.|^2 for different sums %.1e, smallest for equal sums %.2e; free coincidences %d, tested %d, with zero g^2 term %d, smallest largest coefficient %.1e"
              % (p, "%.1e" % free_check(p), w0, lo, total, tested, zero, small), flush=True)
    print("failures:", bad, " peak MB %.0f" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); sys.exit(bad > 0)

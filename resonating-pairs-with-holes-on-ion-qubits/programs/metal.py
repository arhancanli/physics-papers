"""C3, projected metal of hard-core bosons without pairing: det(all positions) det(up) det(down), two holes, 12 or 18 sites. All configurations. Pair correlation <b+_b b_c> and empty bonds;
the resonating state projected to two holes, same cluster, for comparison."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from state import *
LIM = 280 if int(sys.argv[1]) == 12 else 700; T = Kagome(int(sys.argv[1])); N = T.N; ne = N - 2; nu = ne // 2; rng = np.random.default_rng(4); pos = {}
def orb(n, tw, sg=-1):       # hopping with a smooth twist; phase = tw . (displacement); displacement inside an up triangle and, reversed, inside a down triangle
    H = np.zeros((N, N), complex); r = np.array([[0, 0], [.5, 0], [0, .5]])
    for k, t in T.tri:
        for a in range(3):
            b = (a + 1) % 3; d = (r[b] - r[a]) * (1 if k == 0 else -1); ph = np.exp(1j * np.dot(tw, d)); H[t[a], t[b]] += sg * ph; H[t[b], t[a]] += sg * np.conj(ph)
    e, v = np.linalg.eigh(H); return v[:, :n], e[n] - e[n - 1]
sub = np.array(list(itertools.combinations(range(N), nu))); mask = (1 << sub).sum(1); o = np.argsort(mask); sub = sub[o]; mask = mask[o]
comb = np.array(list(itertools.combinations(range(ne), nu))); rest = np.array([[q for q in range(ne) if q not in c] for c in comb]); sgn = np.array([(-1) ** int(sum(c) - nu * (nu - 1) // 2) for c in comb])
def pairmove(K, A, x, z):     # b_{xz} on sorted configuration list: result keys with both empty
    nx, nz, sx, sz = ((K >> U(q)) & U(1) for q in (x, z, N + x, N + z)); m = (nx == 1) & (nz == 1) & (sx != sz); k = K[m] & ~U((1 << x) | (1 << z) | (1 << (N + x)) | (1 << (N + z))); a = A[m] * np.where(sx[m] == 0, 1., -1.) / math.sqrt(2); o = np.argsort(k, kind="stable"); k = k[o]; a = a[o]; i = np.flatnonzero(np.r_[True, k[1:] != k[:-1]]); return k[i], np.add.reduceat(a, i)
def report(name, K, A):
    o = np.argsort(K); K = K[o]; A = A[o]; nn = (abs(A) ** 2).sum(); occ = lambda x: (K >> U(x)) & U(1); e = sum((abs(A[(occ(x) | occ(z)) == 0]) ** 2).sum() for x, z, k in T.bonds) / nn; R = []; X = []
    for c in rng.choice(len(T.bonds), 4, replace=False):
        x, z, _ = T.bonds[c]; k0, a0 = pairmove(K, A, x, z)
        for x2, z2, _ in T.bonds:
            if {x, z} & {x2, z2}: continue
            k1, a1 = pairmove(K, A, x2, z2); i = np.searchsorted(k1, k0); i[i == len(k1)] = 0; R.append((np.conj(a0) * a1[i] * (k1[i] == k0)).sum().real / nn)
    print(f"{name}: configurations {len(K)}, empty bonds {e:.3f}, <b+ b'> disjoint bonds: mean {np.mean(R):.5f}, mean modulus {np.mean(np.abs(R)):.5f}, largest {np.max(np.abs(R)):.5f}; MB {peak(LIM):.0f}", flush=True)
TW = [((.9, 1.7), (1.3, .6)), ((2.1, .8), (.5, 2.3)), ((.4, 1.1), (1.9, .7))]
for tw, tc in TW[:2 if N == 18 else 3]:
    fs, g1 = orb(nu, tw); fc, g2 = orb(ne, tc, 1); D = np.concatenate([np.linalg.det(fs[sub[i:i + 4000]]) for i in range(0, len(sub), 4000)]); K = []; A = []
    for a, b in itertools.combinations(range(N), 2):
        oc = np.array([x for x in range(N) if x not in (a, b)]); ch = np.linalg.det(fc[oc]); up = (1 << oc[comb]).sum(1); dn = (1 << oc[rest]).sum(1)
        K.append((((1 << N) - 1 - (1 << a) - (1 << b)) | (dn << N)).astype(U)); A.append((ch * sgn * D[np.searchsorted(mask, up)] * D[np.searchsorted(mask, dn)]).astype(np.complex64))
    report(f"C3 {N} sites, gaps {g1:.2f} {g2:.2f}", np.concatenate(K), np.concatenate(A))
# resonating state with exactly two holes: all coverings of the other sites, all weights 1, signs +1
K = [0]; A = [1.]; cur = {0: 1.}
K = np.zeros(1, U); A = np.ones(1)
for j, (k, t) in enumerate(sorted(T.tri, key=lambda q: min(q[1]))):      # key: occupation | spins << N ; coverings add up
    nk = [K]; na = [A]
    for a in range(3):
        x, z = t[a], t[(a + 1) % 3]; m = (K & U((1 << x) | (1 << z))) == 0; b = U((1 << x) | (1 << z)); nk += [K[m] | b | U(1 << (N + z)), K[m] | b | U(1 << (N + x))]; na += [A[m] / math.sqrt(2), -A[m] / math.sqrt(2)]
    K = np.concatenate(nk); A = np.concatenate(na); del nk, na; o = np.argsort(K, kind="stable"); K = K[o]; A = A[o]; i = np.flatnonzero(np.r_[True, K[1:] != K[:-1]]); A = np.add.reduceat(A, i); K = K[i]
    done = {x for q, (kk, tt) in enumerate(sorted(T.tri, key=lambda q: min(q[1]))) if q <= j for x in tt if all(y <= j for y, (k3, t3) in enumerate(sorted(T.tri, key=lambda q: min(q[1]))) if x in t3)}
    em = sum(((K >> U(x)) & U(1) == 0).astype(int) for x in done) if done else np.zeros(len(K), int); m = em <= 2; K = K[m]; A = A[m]; peak(LIM)
h = sum(((K >> U(x)) & U(1) == 0).astype(int) for x in range(N)); report(f"R  {N} sites, two holes", K[h == 2], A[h == 2])

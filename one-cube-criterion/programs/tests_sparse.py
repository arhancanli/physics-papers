"""Floating-point tests of the exact inequalities of the paper on small tori (exact ground states, sparse matrices).
These are tests, not proofs; such small systems say nothing about long-range order."""
import itertools, math, resource, sys
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(20270101)

def torus(shape):
    sites = list(itertools.product(*[range(s) for s in shape])); ix = {s: i for i, s in enumerate(sites)}
    bonds = {tuple(sorted((ix[s], ix[tuple((c + (j == k)) % shape[k] for k, c in enumerate(s))]))) for s in sites for j in range(len(shape))}
    return sites, ix, sorted(bonds)

def ground(n, bonds, D, mu, lam):
    N = 1 << n; s = np.arange(N, dtype=np.int32); occ = [((s >> x) & 1).astype(np.int8) for x in range(n)]
    diag = -mu * sum(o.astype(float) for o in occ); rows, cols, vals = [], [], []
    for x, y in bonds:
        diag += 2 * D * (occ[x] - .5) * (occ[y] - .5)
        i = s[occ[x] != occ[y]]; rows.append(i); cols.append(i ^ ((1 << x) | (1 << y))); vals.append(-np.ones(len(i)))
    for x in range(n):
        rows.append(s); cols.append(s ^ (1 << x)); vals.append(-lam * np.ones(N))
    H = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N)) + sp.diags(diag)
    e, v = eigsh(H, k=1, which="SA", tol=1e-13, ncv=20); v = v[:, 0]
    return e[0], np.abs(v) / np.linalg.norm(v), occ, s

def blocks(shape, ix):
    return [(r, [ix[c] for c in itertools.product(*[range(k) for k in r])]) for r in itertools.product(*[[k for k in (1, 2, 3, 4) if k <= L] for L in shape])]

def run(shape, D, mu, lam, st):
    sites, ix, bonds = torus(shape); n = len(sites)
    e, psi, occ, s = ground(n, bonds, D, mu, lam); e0 = ground(n, bonds, D, mu, 0.0)[0]
    a = [np.where(occ[x] == 0, psi[s ^ (1 << x)], 0) for x in range(n)]; c = [np.where(occ[x] == 1, psi[s ^ (1 << x)], 0) for x in range(n)]
    m = float(psi @ (a[0] + c[0])); TT = {}
    for r, b in blocks(shape, ix):
        A = sum(a[x] for x in b) / len(b); C = sum(c[x] for x in b) / len(b)
        t = float(np.sum((C - A) ** 2)); T = float(np.sum((A + C) ** 2)) + t; TT[r] = T
        st["lower"].append(T - m * m - t); st["upper"].append(2 * t - (T - m * m)); st["start"].append(t * len(b) * math.sqrt(lam) / 5)
    for r in TT:                                           # a block and the block twice as large
        if tuple(2 * k for k in r) in TT: st["monotone"].append(TT[r] - TT[tuple(2 * k for k in r)])
    st["energy"].append(e0 - e)                            # so the energy without source is at most E(0) + lam V m

if __name__ == "__main__":
    st = {k: [] for k in ("lower", "upper", "start", "monotone", "energy")}; cases = 0
    for shape in ((10,), (3, 3), (4, 3), (4, 4)):
        for D in ((-1.0, 0.0, 1.0) if shape == (4, 4) else (-1.0, -.9, 0.0, .6, 1.0)):
            for mu in (0.0, float(rng.uniform(-6, 6)), float(rng.choice([-1, 1]) * rng.uniform(6, 12))):
                for lam in (1 / math.prod(shape), float(rng.uniform(.05, 1))):
                    run(shape, D, mu, lam, st); cases += 1
    eps = 1e-9; ok = True
    for k, name in (("lower", "t <= T - m^2"), ("upper", "T - m^2 <= 2t"), ("monotone", "T(2r) <= T(r)"), ("energy", "E(lam) <= E(0)")):
        bad = sum(x < -eps for x in st[k]); ok &= bad == 0; print(f"{name:24s} {len(st[k]):6d} tests, {bad} violations, smallest margin {min(st[k]):.2e}")
    bad = sum(x > 1 + eps for x in st["start"]); ok &= bad == 0; print(f"t <= 5 lam^(-1/2)/|b|    {len(st['start']):6d} tests, {bad} violations, largest quotient {max(st['start']):.3f}")
    ct = {k: [] for k in st}
    for shape in ((3, 3), (4, 3), (4, 4)):
        for mu in (0.0, .3): run(shape, -1.6, mu, .05, ct)
    bad = sum(x < -1e-6 for x in ct["upper"]); print(f"control D = -1.6: 'T - m^2 <= 2t' must fail: {bad} violations in {len(ct['upper'])} tests"); ok &= bad > 0
    print(f"{cases} systems with 9 to 16 sites; peak memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20:.0f} MB"); print("RESULT", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)

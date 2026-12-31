"""Tests of the lemmas and theorems on random small rings.  FLOATING POINT; they verify no proof.  usage: checks.py SEED"""
import sys
from ring import *
rg = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def direct(n, nu, nd, t, xx, K, V, eta):
    "the Hamiltonian (2.1) from creation and annihilation operators applied one by one; modes 0..n-1 up, n..2n-1 down"
    st = [u | w << n for u in configs(n, nu) for w in configs(n, nd)]; ix = {s: k for k, s in enumerate(st)}; H = np.diag(V).astype(float)
    def act(ops, s):
        sg = 1
        for m, cr in reversed(ops):
            if (s >> m & 1) == cr: return 0, 0
            sg *= (-1)**bin(s & ((1 << m) - 1)).count("1"); s ^= 1 << m
        return sg, s
    for k, s in enumerate(st):
        for j in range(n):
            i = (j + 1) % n; e = eta if j == n - 1 else 1; T = []
            for a in (0, n):
                m = (s >> (i + n - a) & 1) + (s >> (j + n - a) & 1); T += [(-e * t[j] * (1 + xx * m), [(i + a, 1), (j + a, 0)]), (-e * t[j] * (1 + xx * m), [(j + a, 1), (i + a, 0)])]
                for b in (0, n): T.append((K[j], [(i + a, 1), (j + b, 1), (i + b, 0), (j + a, 0)]))
            T += [(K[j], [(i, 1), (i + n, 1), (j + n, 0), (j, 0)]), (K[j], [(j, 1), (j + n, 1), (i + n, 0), (i, 0)])]
            for v, ops in T:
                sg, y = act(ops, s)
                if sg: H[ix[y], k] += v * sg
    return H
CASES = [(3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2), (5, 3)]
def draw(o):
    n = o.n; e, W = rg.normal(0, 2, n), rg.normal(0, 1, (n, n)) + rg.uniform(0, 6) * np.eye(n); x = o.occ; f = rg.normal(0, 1, 3**n)     # site energies, density interaction, any function of the occupations
    return rg.uniform(.2, 2, n), x @ e + np.einsum('xi,ij,xj->x', x, W, x) + f[(x @ 3**np.arange(n)).astype(int)]
big = 0.
for n, q in CASES[:6]:
    for M in range(min(q, n - q) + 1):
        o = Ring(n, q, M); t, V = draw(o); K = rg.uniform(0, 1, n); x = rg.uniform(-.3, .3)
        for eta in (1, -1): big = max(big, np.abs(ham(o, t, K, V, eta, x).toarray() - direct(n, q + M, q - M, t, x, K, V, eta)).max())
print("Lemma 2.1, matrices against the operators applied one by one: largest difference %.1e" % big); assert big < 1e-12
def sectors(n, q): return [Ring(n, q, M) for M in range(min(q, n - q) + 1)]
bad = wrong = cases = 0
for rep in range(12):
    for n, q in CASES:
        R = sectors(n, q); n_ = R[0].occ; f = rg.normal(0, 1.5, 3**n); U_ = rg.uniform(0, 8); t = rg.uniform(.2, 2, n); x = rg.uniform(-.3, .3); T = 10**rg.uniform(-.7, 1)
        L = {}
        for o in R:
            V = f[(o.occ @ 3**np.arange(n)).astype(int)] + U_ * (o.occ == 2).sum(1)
            for eta in (1, -1): L[o.M, eta] = low(o, t, 0 * t, V, eta, None, x)
        for o in R:
            if o.q + o.M == n and o.q == o.M: continue                                             # no electron can move
            Z = lambda eta: np.exp(-(L[o.M, eta] - L[o.M, o.allowed][0]) / T).sum() - (np.exp(-(L[o.M + 1, eta] - L[o.M, o.allowed][0]) / T).sum() if (o.M + 1, eta) in L else 0)
            a, b = o.allowed, -o.allowed; cases += 1; bad += not (L[o.M, a][0] < L[o.M, b][0] and Z(a) > Z(b)); wrong += not (L[o.M, b][0] < L[o.M, a][0])
print("Theorem 1, %d cases (ring, spin, temperature), failures %d" % (cases, bad)); assert bad == 0
print("CONTROL Theorem 1 with the two rings interchanged (%d failures):" % wrong, "refused" if wrong == cases else "ACCEPTED")
bad = neg = far = cases = 0
for rep in range(14):
    for n, q in CASES:
        for o in sectors(n, q)[:2]:
            if o.q + o.M == n or o.q == o.M: continue
            t, V = draw(o); V = V + 4 * (o.occ == 2).sum(1); K = rg.uniform(.1, 1, n); x = rg.uniform(-.2, .2); lo, hi = 0., 20.
            while hi - lo > 1e-5 * hi: m = (lo + hi) / 2; lo, hi = (m, hi) if star(o, t, m * K, V, x) >= 1 else (lo, m)
            w, v = np.linalg.eigh(ham(o, t, lo * K, V, o.allowed, x).toarray()); y = v[:, 0] * np.sign(v[:, 0].sum()); cases += 1; bad += not w[0] < low(o, t, lo * K, V, -o.allowed, 1, x)[0]; neg += y.min() <= 0
            far += not low(o, t, 60 * lo * K, V, o.allowed, 1, x)[0] < low(o, t, 60 * lo * K, V, -o.allowed, 1, x)[0]
print("Theorem 2, %d cases exactly at condition (3.1): ordering violated %d, ground state not positive %d" % (cases, bad, neg)); assert bad == neg == 0
print("CONTROL Theorem 2 with 60 times these exchange integrals (%d violations):" % far, "refused" if far else "ACCEPTED")
def total(eta):
    r = 0.
    for M in (0, 1): o = Ring(4, 1, M); r += (1 + (M > 0)) * np.exp(-low(o, np.ones(4), np.zeros(4), 4. * (o.occ == 2).sum(1), eta, None, 0.)).sum()
    return r
a, b = total(1), total(-1); print("ring of 4, two electrons, t=1, U=4, T=1, all spins: Hueckel (allowed) %.4f, Moebius %.4f" % (a, b)); print("CONTROL Theorem 1b with all spins summed:", "refused" if a < b else "ACCEPTED")
nrm = max(np.abs(np.linalg.eigvalsh((o.P[0] - sp.diags(o.pairs[0])).toarray())).max() for n, q in CASES for o in sectors(n, q)); print("norm of the exchange operator of one bond: %.6f (Lemma 4.1 uses 2)" % nrm); assert nrm < 2 + 1e-9
print("peak %.0f MB" % peak()); print("RESULT ok")

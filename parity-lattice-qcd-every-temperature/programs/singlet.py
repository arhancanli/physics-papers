"""Section 7: a finite model with exact sums. A slice (2 x 2 x 2 sites, U(1)) has a few gluon configurations c = 1..n;
neighbouring slices have the weight K(c,c'), a positive definite positive matrix; V = 1; N = 4 slices; one doublet of Wilson quarks.
The proofs of (7.1), Theorem 1.4(a) and Proposition 1.5(a) use only what this model has, so they must hold here exactly.
The configurations differ moderately and K is nearly flat, so that many sequences contribute; their effective number is printed."""
import itertools, sys
import numpy as np
from lattice import Torus, GAM, G5, dg, rss

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n, N, nc = 5, 4, 1
SIZE = 0.12                      # size of the differences between the configurations, in units of pi
L = Torus((N, 2, 2, 2), nc)
sites = L.n // nc
phase = lambda size: [{x: size * rng.uniform(-np.pi, np.pi) for x in L.sites} for _ in range(4)]
th0 = phase(1.0)
conf = []
for _ in range(n):
    d = phase(SIZE)
    conf.append([{x: np.exp(1j * (th0[a][x] + d[a][x]) * (a > 0)) * np.eye(1) for x in L.sites} for a in range(4)])
seqs = list(itertools.product(range(n), repeat=N))
z = 0.3 * rng.normal(size=(n, 2))
K = np.exp(-0.5 * ((z[:, None] - z[None]) ** 2).sum(-1))
w = np.array([np.prod([K[c[s], c[(s + 1) % N]] for s in range(N)]) for c in seqs])
ok = True


def spectra(M):
    out = []
    for c in seqs:
        U = [{x: conf[c[x[0]]][a][(0,) + x[1:]] for x in L.sites} for a in range(4)]
        h = np.kron(G5, np.eye(L.n)) @ L.wilson(U, M, 0.0, np.pi)
        out.append(np.linalg.eigvalsh(h))
    return np.array(out)


for M in (4.5, 2.0, 0.0):
    lam = spectra(M)
    f1 = lambda b0, b3, mu: np.sum(np.log(lam + 1j * (b0 + b3 + mu)) + np.log(lam + 1j * (b0 - b3 - mu)), 1)     # log det(h+ib+) det(h+ib-)
    asym = abs(lam + lam[:, ::-1]).max()
    for mu in (0.0, 0.1):
        base = np.sum(np.log(lam ** 2 + mu ** 2), 1)
        top = base.max()
        p = w * np.exp(base - top)
        Z = p.sum()
        eff = Z ** 2 / (p ** 2).sum()
        # Theorem 1.4(a): Phi(x) and <c0^2>
        q = []
        for x in (0.02, 0.05, 0.1, 0.3, 1.0, 3.0):
            Phi = (w * np.exp(np.sum(np.log((lam + x) ** 2 + mu ** 2), 1) - top)).sum() / Z
            q.append(np.log(Phi) / (4 * nc * sites * np.arcsinh(x * x / 2)))
        a, b = (lam / (lam ** 2 + mu ** 2)).sum(1), ((lam ** 2 - mu ** 2) / (lam ** 2 + mu ** 2) ** 2).sum(1)
        c0 = (p * (2 * b - 4 * a ** 2)).sum() / Z / sites ** 2
        odd = (p * a).sum() / Z / sites
        # (7.1) reflection positivity for a random function of the slices 1, 2; the reflected function depends on 0, 3
        Psi = rng.normal(size=(20, n, n))
        rp = min(sum(p[i] * P[c[1], c[2]] * P[c[0], c[3]] for i, c in enumerate(seqs)) / Z for P in Psi)
        good = eff > 20 and max(q) <= 1 and c0 >= -4 * nc / sites and abs(odd) < 1e-10 and rp >= -1e-12
        ok &= good
        print("M=%.1f mu=%.1f: %d sequences, effective number %.0f | asymmetry of spectra up to %.0e, |sum of odd function|/V up to %.0e, its mean %.0e | log Phi/bound at most %.3f | <c0^2> = %+.4f >= %.3f | (7.1) smallest of 20: %.3f %s"
              % (M, mu, len(seqs), eff, asym, abs(a).max() / sites, abs(odd), max(q), c0, -4 * nc / sites, rp, "" if good else "BAD"))
    # Proposition 1.5(a), mu = 0
    cs, sm, sym = 0.0, 1.0, 0.0
    top = np.sum(np.log(lam ** 2 + 1), 1).max()
    ZZ = lambda b0, b3: (w * np.exp(f1(b0, b3, 0.0) - top)).sum()
    for b0, b3 in ((0.05, 0.0), (0.2, 0.0), (0.2, 0.1), (0.1, 0.3), (0.7, 0.2), (1.0, 0.0)):
        k = abs(ZZ(b0, b3)) ** 2 / (ZZ(0, b0 + b3) * ZZ(0, b0 - b3)).real
        cs, sm = max(cs, k), min(sm, k)
        sym = max(sym, abs(ZZ(b0, b3) / ZZ(b3, b0) - 1))
    good = cs <= 1 + 1e-9 and (sym < 1e-8 or M != 0)
    ok &= good
    print("M=%.1f: |Z(b0,b3)|^2 / Z(0,b0+b3) Z(0,b0-b3) between %.6f and %.6f; Z(b0,b3)/Z(b3,b0)-1 up to %.0e%s %s" % (M, sm, cs, sym, " (exact symmetry at bare mass -4)" if M == 0 else "", "" if good else "BAD"))
print("RESULT", "ok" if ok else "FAIL")
print("memory %.0f MB" % rss(), file=sys.stderr)

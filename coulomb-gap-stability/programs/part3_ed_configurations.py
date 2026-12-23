"""Part 3. Exact diagonalisation, program B, written separately from program A: configurations (tuples of charges) in one
charge sector at a time, matrix elements from the definition of the ladder operators, dense diagonalisation for small
sectors and an own Lanczos iteration with full reorthogonalisation for the others. The gap is taken over all sectors.
Usage: part3_ed_configurations.py Lx Ly J lam w0"""
import sys, itertools
import numpy as np

def sector_levels(pts, Q, J, lam, w0, want):
    n = len(pts); conf = np.array([c for c in itertools.product((-1, 0, 1), repeat=n) if sum(c) == Q], dtype=np.int64)
    key = ((conf + 1) * 3 ** np.arange(n)).sum(1); order = np.argsort(key); conf, key = conf[order], key[order]
    d = np.array([[0.0 if a == b else ((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) ** -0.5 for b in pts] for a in pts])
    e = (conf ** 2).sum(1) * (1 + lam * w0 / 2) + 0.5 * lam * np.einsum("ci,ij,cj->c", conf, d, conf)
    moves = []
    for i in range(n):
        for j in range(n):
            if i != j and abs(d[i, j] - 1) < 1e-12:             # raise at i, lower at j: every matrix element is sqrt2*sqrt2 * J/2 = J
                ok = np.nonzero((conf[:, i] < 1) & (conf[:, j] > -1))[0]
                moves.append((ok, np.searchsorted(key, key[ok] + 3 ** i - 3 ** j)))
    def mul(v):
        out = e * v
        for a, b in moves: out[b] += J * v[a]
        return out
    N = len(conf)
    if N <= 1200:
        M = np.array([mul(c) for c in np.eye(N)]); return np.linalg.eigvalsh((M + M.T) / 2)[:want]
    rng = np.random.default_rng(5); found, vecs = [], []
    for _ in range(want):                                      # Lanczos with full reorthogonalisation, deflated by the vectors found
        v = rng.normal(size=N); basis, al, be = [], [], []; old = None
        for step in range(220):
            for u in vecs: v -= u * (u @ v)
            for u in basis: v -= u * (u @ v)
            for u in basis: v -= u * (u @ v)
            nv = np.linalg.norm(v)
            if step: be.append(nv)
            if nv < 1e-11: be = be[:len(al) - 1]; break
            v = v / nv; basis.append(v); w = mul(v); al.append(v @ w); v = w - al[-1] * basis[-1]
            if step % 10 == 9:
                t = np.linalg.eigvalsh(np.diag(al) + np.diag(be, 1) + np.diag(be, -1))[0]
                if old is not None and abs(t - old) < 1e-13: break
                old = t
        m = len(al); be = be[:m - 1]; w_, U = np.linalg.eigh(np.diag(al) + np.diag(be, 1) + np.diag(be, -1))
        found.append(w_[0]); x = np.array(basis[:m]).T @ U[:, 0]; vecs.append(x / np.linalg.norm(x))
    return np.sort(found)

def levels(Lx, Ly, J, lam, w0, count=3):
    pts = [(x, y) for x in range(Lx) for y in range(Ly)]; n = len(pts); out = []
    for Q in range(-n, n + 1): out += list(sector_levels(pts, Q, J, lam, w0, 2 if Q == 0 else 1))
    return np.sort(np.array(out))[:2]

if __name__ == "__main__":
    Lx, Ly = int(sys.argv[1]), int(sys.argv[2]); J, lam, w0 = map(float, sys.argv[3:6])
    e = levels(Lx, Ly, J, lam, w0); print("levels", *(f"{v:.12f}" for v in e), " gap", f"{e[1]-e[0]:.12f}")

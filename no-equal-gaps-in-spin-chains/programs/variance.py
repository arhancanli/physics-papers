# Illustration (floating point): how much does <Z_0> still fluctuate in time, after infinitely long waiting?
# chain (J,D,h,g) = (3,2,1,4) against the free chain (3,2,1,0); start: (N-1)/2 neighbouring spins down, the others up; plus 200 random starts.
# Chain with g=4: sum_{j!=k} p_j p_k |A_jk|^2, which is the time variance if no two gaps are equal (proved at this point for N=5,7 by enclosure.py).
# Free chain: exact value 4m(N-m)/N^3, m = number of down spins (one-particle motion).  Both checked by random times at N=7.
import sys, resource, numpy as np, scipy.sparse as sp
def sectors(N, J, D, h, g):
    n = 2**N; s = np.arange(n); bit = [(s >> x) & 1 for x in range(N)]; H = sp.csr_matrix((n, n), dtype=complex)
    for x in range(N):
        y = (x+1) % N; f = s ^ (1 << x) ^ (1 << y); zx, zy = 1-2*bit[x], 1-2*bit[y]
        amp = J*(1 - zx*zy) + D*(1j*zy - 1j*zx)                       # XX+YY ; X_x Y_y - Y_x X_y, acting on |s>
        H = H + sp.csr_matrix((amp, (f, s)), (n, n)) + sp.diags(h*zx.astype(complex)) + sp.csr_matrix((np.full(n, g+0j), (s ^ (1 << x), s)), (n, n))
    T = ((s << 1) & (n-1)) | (s >> (N-1)); orb = [s]
    for _ in range(N-1): orb.append(T[orb[-1]])
    orb = np.array(orb); rep = np.nonzero((orb.min(0) == s) & (s != 0) & (s != n-1))[0]; out = []
    for k in range(N):
        r, c = orb[:, rep].ravel(), np.tile(np.arange(len(rep)), N); v = np.repeat(np.exp(-2j*np.pi*k*np.arange(N)/N), len(rep))/np.sqrt(N); m = len(rep)
        if k == 0: r, c, v, m = np.r_[r, 0, n-1], np.r_[c, m, m+1], np.r_[v, 1, 1], m+2
        B = sp.csr_matrix((v, (r, c)), (n, m)); out.append((B, *np.linalg.eigh((B.conj().T @ H @ B).toarray())))
    return out, (1-2*bit[0]).astype(float), H
def spread(sec, z, starts):
    P = [np.abs(B[starts, :] @ U)**2 for B, E, U in sec]; var = np.zeros(len(starts)); w = np.zeros(len(starts))
    for i, (B1, E1, U1) in enumerate(sec):
        for j in range(i, len(sec)):
            B2, E2, U2 = sec[j]; A = U1.conj().T @ ((B1.conj().T @ sp.diags(z) @ B2) @ U2); A2 = np.abs(A)**2
            if i == j: d = np.diag(A).real; w += P[i] @ d; np.fill_diagonal(A2, 0)
            var += (1 if i == j else 2)*((P[i] @ A2)*P[j]).sum(1)
    return var, w
def sampled(H, z, b, rng, n=6000):
    E, V = np.linalg.eigh(H.toarray()); c = V[b].conj(); t = rng.uniform(0, 1e7, n)
    f = np.array([(np.abs(V @ (np.exp(-1j*E*x)*c))**2 @ z) for x in t]); return f.var(), f.mean()
if __name__ == "__main__":
    rng = np.random.default_rng(5); print("  N   1/N     free chain | with field g=4: start=block  long-time mean | 200 random starts: mean variance, largest")
    for N in (5, 7, 11, 13):
        m = (N-1)//2; b = 2**m-1; free = 4*m*(N-m)/N**3; sec, z, H = sectors(N, 3, 2, 1, 4)
        st = np.r_[b, rng.integers(1, 2**N-1, 200)]; var, w = spread(sec, z, st); tr = sum((E**2).sum() for _, E, _ in sec)/2**N
        assert abs(tr - N*(2*9+2*4+1+16)) < 1e-6*tr                    # trace of H^2
        print("%3d  %.4f  %.5f    | %.6f   %+.4f | %.6f  %.6f" % (N, 1/N, free, var[0], w[0], var[1:].mean(), var[1:].max()), flush=True)
        if N == 7:
            v, a = sampled(H, z, b, rng); print("     check by 6000 random times, N=7: with field %.6f (mean %+.4f)" % (v, a), end="")
            v, a = sampled(sectors(N, 3, 2, 1, 0)[2], z, b, rng); print(" ; free %.5f (mean %+.4f, formula %+.4f)" % (v, a, 1-2*m/N), flush=True)
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
        if peak > 280: sys.exit("memory limit")
    print("peak MB %.0f" % peak)

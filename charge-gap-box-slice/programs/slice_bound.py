"""One imaginary-time slice: lower bound and upper bound of the charge gap, with and without noise in the data.
Sparse matrices in the sectors N-1, N, N+1 (up to 16 sites), G^- and G^+ computed separately. Floating point.
usage: python slice_bound.py ladder RUNGS | dimer L RATIO | field L U
ladder: two legs, all bonds t = 1, V = 2 (isotropic Heisenberg ladder, J = 2t), no site energies
dimer:  ring, bonds t = 1, RATIO, 1, RATIO, ..., V = 2t on each bond, no site energies
field:  ring, t = 1, V = 2, site energies -U/2, +U/2
"""
import sys, resource
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, expm_multiply
kind, a = sys.argv[1], [float(x) for x in sys.argv[2:]]
if kind == 'ladder':
    R = int(a[0]); n = 2*R; bonds = [(2*i, 2*i+1, 1., 2.) for i in range(R)]
    bonds += [(2*i+l, 2*((i+1) % R)+l, 1., 2.) for i in range(R) for l in (0, 1)]; u = np.zeros(n); reps = [0]
elif kind == 'dimer':
    n = int(a[0]); bonds = [(x, (x+1) % n, (1., a[1])[x % 2], 2*(1., a[1])[x % 2]) for x in range(n)]; u = np.zeros(n); reps = [0]
else:
    n = int(a[0]); bonds = [(x, (x+1) % n, 1., 2.) for x in range(n)]; u = a[1]/2*(-1.)**(np.arange(n)+1); reps = [0, 1]
mu = np.zeros(n)
for x, y, t, V in bonds: mu[x] += V/2; mu[y] += V/2
mu = mu[0]                                                         # particle-hole symmetric chemical potential
N = n//2; allstates = np.arange(1 << n, dtype=np.int64)
cnt = np.zeros(1 << n, dtype=np.int8)
for x in range(n): cnt += ((allstates >> x) & 1).astype(np.int8)
S = {M: allstates[cnt == M].copy() for M in (N-1, N, N+1)}; del allstates, cnt

def hamiltonian(M):
    s = S[M]; d = -mu*M*np.ones(len(s)); rows, cols, val = [], [], []
    for x in range(n): d += u[x]*((s >> x) & 1)
    for x, y, t, V in bonds:
        p, q = (s >> x) & 1, (s >> y) & 1; d += V*p*q
        j = np.where(p != q)[0]; rows.append(np.searchsorted(s, s[j] ^ ((1 << x) | (1 << y)))); cols.append(j); val.append(-t*np.ones(len(j)))
    return sp.csr_matrix((np.concatenate(val), (np.concatenate(rows), np.concatenate(cols))), shape=(len(s),)*2)+sp.diags(d).tocsr()
H = {M: hamiltonian(M) for M in S}; E = {}
for M in S:
    w, v = eigsh(H[M], k=1, which='SA', v0=np.ones(len(S[M])), tol=1e-12); E[M] = w[0]
    if M == N: f = np.abs(v[:, 0])
gap = E[N+1]+E[N-1]-2*E[N]
def image(z, M):                                                   # b_z f (M = N-1) or b*_z f (M = N+1)
    occ = ((S[N] >> z) & 1) == (1 if M < N else 0); v = np.zeros(len(S[M])); v[np.searchsorted(S[M], S[N][occ] ^ (1 << z))] = f[occ]; return v
Ts = np.concatenate([np.arange(1, 21)*.5, np.arange(11, 41)*1.]); G = {}
for M in (N-1, N+1):
    R = np.array([image(z, M) for z in range(n)]); A = H[M]-E[N]*sp.identity(len(S[M])); tr = A.diagonal().sum()
    g = np.zeros((len(reps), n, len(Ts)))
    for c, x in enumerate(reps):
        v, t0 = R[x].copy(), 0.
        for i, T in enumerate(Ts): v = expm_multiply(-(T-t0)*A, v, traceA=-(T-t0)*tr); t0 = T; g[c, :, i] = R @ v
    G[M] = np.maximum(g, 0)
    if M < N: occ = (R**2).sum(1)
weight = {N-1: occ, N+1: 1-occ}

def bounds(noise=None, rng=None, size=.01, usecut=True):
    """Lower and upper bound at every T. noise: None; 'relative' normal error size*G in every entry; 'absolute' normal error size;
    'counting' G*size events are counted (Poisson). The bounds use G plus or minus three standard deviations."""
    up = np.zeros(len(Ts)); s = np.zeros((2, len(Ts)))
    for k, M in enumerate((N-1, N+1)):
        g = G[M]; w = weight[M]; wh = w
        if noise is None: hi = lo = g
        elif noise == 'counting':
            est = rng.poisson(g*size)/size; r = 3*np.sqrt(est/size+2.25/size**2); hi = est+4.5/size+r; lo = est+4.5/size-r
        else:
            sd = size*g if noise == 'relative' else size*np.ones_like(g)
            est = g+sd*rng.standard_normal(g.shape); hi = np.maximum(est, 0)+3*sd; lo = est-3*sd
        dhi = np.array([hi[c, x] for c, x in enumerate(reps)]); dlo = np.array([lo[c, x] for c, x in enumerate(reps)])
        if noise is not None:
            wh = np.minimum(1, 1.01*w)
            if usecut: hi = np.minimum(hi, np.sqrt(dhi[:, None, :]*dhi.max(0)[None, None, :]))    # Cauchy-Schwarz, far sites
        s[k] = (np.sqrt(wh[None, :, None]*hi)).sum(1).max(0)
        with np.errstate(divide='ignore', invalid='ignore'):
            r = np.where(dlo > 0, np.array([wh[x] for x in reps])[:, None]/np.maximum(dlo, 1e-300), np.inf); up += np.log(r.min(0))/Ts
    return 2/Ts*np.log(1/(4*s[0]*s[1])), up
low, up = bounds(); on = G[N-1][0, 0]
print(f"{' '.join(sys.argv[1:])}: {n} sites, N = {N}, charge gap {gap:.4f} t, density of site 0: {occ[0]:.4f}")
last = None
for c in (8, 12, 16, 24, 32, 48):
    i = int(np.argmin(abs(Ts*gap-c)))
    if i != last and abs(Ts[i]*gap-c) < 3: print(f"  tT {Ts[i]:5.1f}  T gap {Ts[i]*gap:5.1f}  on-site line {on[i]:.1e}  {low[i]:7.3f} <= {gap:.3f} <= {up[i]:.3f}   lower/gap {low[i]/gap:.2f}")
    last = i
rng = np.random.default_rng(1)
for noise, size in (('relative', .01), ('absolute', 1e-3), ('absolute', 1e-5), ('counting', 1e6), ('counting', 1e9)):
    for cut in (True, False):
        runs = [bounds(noise, rng, size, cut) for _ in range(200)]; lo = np.array([r[0] for r in runs]); hi = np.median([r[1] for r in runs], axis=0)
        i, j = int(np.median(lo, axis=0).argmax()), int(hi.argmin())
        print(f"  {noise} {size:g}, cut {'yes' if cut else 'no '}: tT {Ts[i]:4.1f} lower bound median {np.median(lo[:, i]):.3f}, range {lo[:, i].min():.3f} to {lo[:, i].max():.3f} (exact data {low[i]:.3f})"
              + (f"; tT {Ts[j]:4.1f} upper bound median {hi[j]:.3f}" if cut else ""))
print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

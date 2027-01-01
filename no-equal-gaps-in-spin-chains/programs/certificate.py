# Exact certificate: does almost every translation invariant Hamiltonian of a given class have no two equal gaps?
# G (the discriminant of Q(x) = prod_{i<=j} (x-E_i-E_j)) is an integer polynomial in the matrix entries of the local terms h. It is not the zero
# polynomial as soon as Q is square-free modulo a prime at ONE integer matrix h (the Hermitian h are Zariski dense in all matrices h).
# usage: certificate.py d:range:group[:kind] ...   e.g. 2:2:9  2:3:4  3:2:5  2:2:2x2 ; kind: mirror (h symmetric under exchange), free (no ZZ, no X field)
import sys, itertools, random, time, resource
import numpy as np
from flint import nmod_poly, nmod_mat
p = 2147483629                              # prime, 2^31 - 19, larger than the degree of Q
assert all(p % q for q in range(2, 46341))
def inv_series(f, n):                        # 1/f modulo x^n
    g = nmod_poly([pow(int(f[0]), -1, p)], p); m = 1
    while m < n:
        m = min(2*m, n); ft = trunc(f, m); g = trunc(g*(2-trunc(ft*g, m)), m)
    return g
def arr(f, n): return np.fromiter((int(f[i]) for i in range(n)), np.int64, n)      # first n coefficients, padded with zeros
def poly(a): return nmod_poly(a.tolist(), p)
def trunc(f, n): return f if f.degree() < n else poly(arr(f, n))
def cumprod(a):
    def run(x=1):
        for b in a: x = x*int(b) % p; yield x
    return np.fromiter(run(), np.int64)
def log_series(f, n): return trunc(f.derivative()*inv_series(f, n), n-1).integral()
def exp_series(f, n):
    g = nmod_poly([1], p); m = 1
    while m < n:
        m = min(2*m, n); g = trunc(g*(1+trunc(f, m)-log_series(g, m)), m)
    return g
def hamiltonian(d, k, dims, kind, rng):
    sites = list(itertools.product(*map(range, dims))); ns = len(sites); pos = {s: i for i, s in enumerate(sites)}; n = d**ns
    H = [[0]*n for _ in range(n)]; pw = [d**i for i in range(ns)]
    for ax in range(len(dims)):
        m = d**k; h = [[rng.randrange(p) for _ in range(m)] for _ in range(m)]
        dig = [[(a//d**i) % d for i in range(k)] for a in range(m)]
        if kind == 'mirror':
            r = [sum(x*d**(k-1-i) for i, x in enumerate(g)) for g in dig]; h = [[(h[a][b]+h[r[a]][r[b]]) % p for b in range(m)] for a in range(m)]
        if kind == 'free':                   # J, gamma, D, field: entries of XX+YY, XX-YY, XY-YX, Z only
            j1, j2, g1, g2, z = (rng.randrange(p) for _ in range(5)); h = [[0]*4 for _ in range(4)]
            h[1][2] = j1; h[2][1] = j2; h[0][3] = h[3][0] = g1; h[0][0] = z; h[3][3] = -z
        for s in sites:
            t = []
            for i in range(k): u = list(s); u[ax] = (u[ax]+i) % dims[ax]; t.append(pos[tuple(u)])
            if len(set(t)) < k: raise SystemExit('range longer than the ring')
            for x in range(n):
                dg = [(x//pw[i]) % d for i in t]; b = sum(v*d**i for i, v in enumerate(dg)); base = x-sum(v*pw[i] for v, i in zip(dg, t))
                row = H[x]
                for a in range(m):
                    if h[b][a]: y = base+sum(v*pw[i] for v, i in zip(dig[a], t)); row[y] = (row[y]+h[b][a]) % p
    return nmod_mat(n, n, [e for r in H for e in r], p), n
def test(spec, seed=1):
    f = spec.split(':'); d, k, dims, kind = int(f[0]), int(f[1]), tuple(map(int, f[2].split('x'))), (f[3] if len(f) > 3 else '')
    t0 = time.time(); H, n = hamiltonian(d, k, dims, kind, random.Random(seed)); c = H.charpoly(); M = n*(n+1)//2; del H
    co = arr(c, n+1); rev = poly(co[::-1]); num = poly(np.arange(n, 0, -1)*co[:0:-1] % p)
    ps = arr(trunc(num*inv_series(rev, M+1), M+1), M+1); assert ps[0] == n                               # power sums of the levels
    fac = cumprod(np.maximum(np.arange(M+1), 1)); last = pow(int(fac[M]), -1, p)
    ifa = cumprod(itertools.chain([last], range(M, 0, -1)))[::-1]                                         # 1/k!
    P = poly(ps*ifa % p); S = P*P; del P
    S = arr(S, M+1)+ps*ifa % p*cumprod(itertools.chain([1], itertools.repeat(2, M))) % p; del ps          # exponential generating function of 2 s_k
    s = S % p*((p+1)//2) % p*fac % p; assert s[0] == M; del S                                             # s_k = sum over pairs i<=j of (E_i+E_j)^k
    L = np.zeros(M+1, np.int64); L[1:] = (p-s[1:])*(ifa[1:]*fac[:-1] % p) % p; del s, ifa, fac; L = poly(L) # Q reversed = exp(-sum s_k x^k/k)
    Q = exp_series(L, M+1); del L; Q = poly(arr(Q, M+1)[::-1])
    g = Q.gcd(Q.derivative()).degree()
    print(f"d={d} range {k} group {f[2]} {kind}: levels {n}, pair sums {M}, degree of gcd(Q,Q') = {g}: {'NO EQUAL GAPS for almost every h' if g == 0 else 'equal pair sums at this h'}"
          f"  [{time.time()-t0:.0f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB]", flush=True)
    return g
if __name__ == "__main__":
    for a in sys.argv[1:]: test(a)

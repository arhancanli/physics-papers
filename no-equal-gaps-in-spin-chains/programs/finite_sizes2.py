# Second program for rings of 11 to 32 qubits, written from the statements of the paper and not from finite_sizes.py.
# Differences: sums of sines are compared exactly, as integer vectors in the ring Z[z], z = exp(i pi/N), reduced by the cyclotomic polynomial (no modulus);
# the second-order terms use a 4 x 4 determinant, another prime and other parameters. Label j = momentum pi j/N; grid I: j even, grid H: j odd.
# usage: finite_sizes2.py N1 N2 [control]      control: V_1 replaced by 0, the levels of a block must then stay equal
import sys, itertools as it, random, time
from collections import Counter, defaultdict
import numpy as np
def cyclotomic(n):                                            # coefficients of Phi_n, lowest first
    f = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0:
            g = cyclotomic(d); q = [0]*(len(f)-len(g)+1); f = f[:]
            for i in range(len(q)-1, -1, -1):
                q[i] = f[i+len(g)-1]
                for j, c in enumerate(g): f[i+j] -= q[i]*c
            assert not any(f); f = q
    return f
def sines(N):                                                 # z^j - z^-j as integer vectors
    F = cyclotomic(2*N); d = len(F)-1; R = []; x = [1]+[0]*(d-1)
    for _ in range(2*N): R.append(x); t = x[-1]; x = [0]+x[:-1]; x = [a-t*b for a, b in zip(x, F)]
    assert x == R[0]; R = np.array(R); return np.array([R[j]-R[-j % (2*N)] for j in range(2*N)])
def grid(N, o): return [j for j in range(1, N) if j % 2 == o], [j for j in (0, N) if j % 2 == o]
def partners(N, o, rmax):                                     # usable T without the signs of v: (half full modes, filled single modes, P, U, number of full or empty pairs)
    pairs, single = grid(N, o); s = S; lim = len(pairs)-(2 if N % 2 == 0 else 0)
    for r in range(min(rmax, lim)+1):
        for F in it.combinations(pairs, r):
            for e in it.product((1, -1), repeat=r):
                v = [a*s[j] for a, j in zip(e, F)]; ok = True
                for m in range(1, 1 << r):
                    if not np.any(sum(v[i] for i in range(r) if m >> i & 1)): ok = False; break
                if not ok: continue
                U = tuple(sum(v, 0*s[0])); k = [a*j % (2*N) for a, j in zip(e, F)]
                for z in it.product((0, 1), repeat=len(single)):
                    if (r+sum(z)) % 2 == 1-o: yield k, [j for a, j in zip(z, single) if a], (sum(k)+sum(a*j for a, j in zip(z, single))) % (2*N), U, len(pairs)-r
def same(N, pairs):                                           # classes of sign choices on the given pairs with equal U and equal P
    U = np.zeros((1, S.shape[1]), np.int16); P = np.zeros(1, np.int16)
    for j in pairs: U = np.concatenate([U+S[j], U-S[j]]).astype(np.int16); P = np.concatenate([P+j, P-j]) % (2*N)
    _, inv, c = np.unique(np.column_stack([U, P.astype(np.int16)]), axis=0, return_inverse=True, return_counts=True); return inv.ravel(), c
def prime(N):
    def strong(n):                                            # strong test with the first 12 primes: a proof below 3*10^23 (Sorenson and Webster 2017)
        d, r = n-1, 0
        while d % 2 == 0: d //= 2; r += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d, n); y = x in (1, n-1)
            for _ in range(r-1): x = x*x % n; y |= x == n-1
            if not y: return False
        return True
    q = (2**45//(4*N))*4*N+1
    while not strong(q): q += 4*N
    g = 2
    while pow(g, (q-1)//2, q) == 1 or any(pow(g, (q-1)//l, q) == 1 for l in range(3, 2*N+1) if 2*N % l == 0): g += 1
    return q, pow(g, (q-1)//(2*N), q)
def root(a, q):                                               # square root modulo q (Tonelli and Shanks)
    m, e = q-1, 0
    while m % 2 == 0: m //= 2; e += 1
    c = next(pow(x, m, q) for x in range(2, 99) if pow(x, (q-1)//2, q) == q-1); x = pow(a, (m+1)//2, q); t = pow(a, m, q)
    while t != 1:
        i, y = 0, t
        while y != 1: y = y*y % q; i += 1
        b = pow(c, 1 << (e-i-1), q); x = x*b % q; c = b*b % q; t = t*c % q; e = i
    return x
def det(M, q):
    if len(M) == 1: return M[0][0]
    return sum((-1)**i*M[0][i]*det([r[:i]+r[i+1:] for r in M[1:]], q) for i in range(len(M))) % q
def small(N, control):
    q, w = prime(N); z = [pow(w, j, q) for j in range(2*N)]; rng = random.Random(77*N); inv2 = (q+1)//2
    while True:                                               # J, h, gamma with all Lambda in the field: e[j] = exp(i phi_j) squared is (A+iB)/Lambda
        J, h, g = (rng.randrange(1, q) for _ in range(3)); L = [0]*(2*N); E = [1]*(2*N); ok = True
        for j in range(N+1):
            A = (2*J*(z[j]+z[-j % (2*N)])-2*h) % q; iB = 2*g*(z[j]-z[-j % (2*N)]) % q; x = (A*A-iB*iB) % q
            if j % N == 0: L[j] = A; continue
            if x == 0 or pow(x, (q-1)//2, q) != 1: ok = False; break
            L[j] = L[-j % (2*N)] = root(x, q); E[j] = (A+iB)*pow(L[j], -1, q) % q; E[-j % (2*N)] = pow(E[j], -1, q)
        if ok: break
    sn = lambda j: (z[j % (2*N)]-z[-j % (2*N)]) % q; out = []
    def second(occ, D):                                       # sum over changes of four modes with a D-term; the other terms are equal in a block
        t = 0
        for c in it.combinations(sorted(occ), 4):
            e = [1 if occ[j] else -1 for j in c]; k = [a*j % (2*N) for a, j in zip(e, c)]
            if sum(k) % (2*N) or any((a+b) % (2*N) == 0 for a, b in it.combinations(k, 2)): continue
            M1 = [[E[x] for x in k], e, [z[x]*E[x] for x in k], [a*z[x] for a, x in zip(e, k)]]                      # columns times exp(i phi)
            M2 = [[E[-x % (2*N)] for x in k], e, [z[-x % (2*N)]*E[-x % (2*N)] for x in k], [a*z[-x % (2*N)] for a, x in zip(e, k)]]  # conjugate
            den = sum(a*L[j] for a, j in zip(e, c))+D*sum(sn(x) for x in k); t += det(M1, q)*det(M2, q)*pow(den, -1, q)
        return t % q
    energy = lambda occ: sum(L[j] for j, x in occ.items() if x)
    for o in (0, 1):
        pairs, single = grid(N, o); T = defaultdict(list)
        for k, zz, P, U, nv in partners(N, 1-o, N): T[P].append((k, zz, U, nv))
        few = 0; npairs = 0; bad = 0; big = 1; seen = {}
        for r in range(len(pairs)+1):
            for F in it.combinations(pairs, r):
                inv, cnt = same(N, F); rest = [j for j in pairs if j not in F]; first = {}; big = max(big, int(cnt.max()))
                mem = defaultdict(list)
                for i, c in enumerate(inv): mem[c].append(i)
                for c, idx in mem.items():
                    sg = [[1 if i >> n & 1 == 0 else -1 for n in range(r)] for i in idx]     # order of np.concatenate: first pair = lowest bit
                    U = tuple(sum((a*S[j] for a, j in zip(sg[0], F)), 0*S[0])); assert all(tuple(sum((a*S[j] for a, j in zip(x, F)), 0*S[0])) == U for x in sg)
                    for zz in it.product((0, 1), repeat=len(single)):
                        if (r+sum(zz)) % 2 == o: continue
                        P = (sum(a*j for a, j in zip(sg[0], F))+sum(a*j for a, j in zip(zz, single))) % (2*N)
                        if (P, U) not in seen:                # different v up to a common sign, at least: every (half full set, singles) gives 2^nv, halved for even N
                            seen[P, U] = sum(2**n for f, x, n in {(frozenset(min(y, 2*N-y) for y in k), tuple(x), nv) for k, x, V, nv in T[P] if V != U})//(2-N % 2)
                        few += seen[P, U] < 4
                        if len(sg) == 1: continue
                        for full in it.product((0, 1), repeat=len(rest)):
                            npairs += len(sg)*(len(sg)-1)//2; occs = []
                            for x in sg:
                                occ = {j: a for a, j in zip(zz, single)}
                                for a, j in zip(full, rest): occ[j] = occ[2*N-j] = a
                                for a, j in zip(x, F): occ[j] = int(a > 0); occ[2*N-j] = int(a < 0)
                                occs.append(occ)
                            good = set()
                            for k, x, V, nv in T[P]:
                                if V == U: continue
                                h = {min(y, 2*N-y) for y in k}; p2, s2 = grid(N, 1-o); f2 = [j for j in p2 if j not in h]
                                for m in range(min(1 << nv, 8)):
                                    occ = {j: int(j in x) for j in s2}
                                    for i, j in enumerate(f2): occ[j] = occ[2*N-j] = m >> i & 1
                                    for y in k: occ[y] = 1; occ[2*N-y] = 0
                                    v = tuple(occ[j]+occ[2*N-j]-1 for j in p2)+tuple(2*occ[j]-1 for j in s2); v = max(v, tuple(-a for a in v))
                                    if v in good: continue
                                    du = (sum(sn(j) for j, a in occs[0].items() if a)-sum(sn(j) for j, a in occ.items() if a)) % q
                                    D = (energy(occ)-energy(occs[0]))*pow(du, -1, q) % q; val = [0 if control else second(a, D) for a in occs]
                                    if len(set(val)) == len(val): good.add(v)
                                    if len(good) == 4: break
                                if len(good) == 4: break
                            bad += len(good) < 4
        out.append(f"grid {'IH'[o]}: largest block {big}, pairs in blocks {npairs}, blocks without 4 good T {bad}, classes without 4 usable T {few}")
    return out
def count(N):
    out = []; C = []
    for o in (0, 1):
        c = defaultdict(Counter)
        for k, zz, P, U, nv in partners(N, o, 4): c[P][U] += 2**nv
        assert len(c) == N; C.append(c)
    for o in (0, 1):
        B = int(same(N, grid(N, o)[0])[1].max()); m = min(sum(c.values())-max(c.values()) for c in C[1-o].values())//(2 if o and N % 2 == 0 else 1)
        need = (B-1)*(N*(N-1)*(N-2)//6-1)+96; out.append(f"grid {'IH'[o]}: largest block {B}, different D_T {m}, needed more than {need}: {'ok' if m > need else 'NOT ENOUGH'}")
    return out
for N in range(int(sys.argv[1]), int(sys.argv[2])+1):
    t0 = time.time(); S = sines(N); r = small(N, len(sys.argv) > 3) if N <= 16 else count(N)
    print(f"N={N} "+" | ".join(r)+f"  [{time.time()-t0:.0f} s]", flush=True)

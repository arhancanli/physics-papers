# The finite part of the proof for rings of 11 to 32 qubits (also run for 9 and 10). Integers modulo a prime only.
# A number that is zero stays zero modulo the prime, so "different from zero modulo p" proves "different from zero", and counts of
# different values can only become too small, block sizes only too large. Labels: mode j stands for the momentum pi j/N; grid I: j even, grid H: j odd.
# usage: finite_sizes.py N1 N2 [control]
import sys, itertools, math, random, resource, time
from collections import defaultdict
import numpy as np
def isprime(n):                              # strong test with the first 12 primes: a proof of primality below 3*10^23 (Sorenson and Webster 2017)
    d, e = n-1, 0
    if n < 2: return False
    while d % 2 == 0: d //= 2; e += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % a == 0: return n == a
        x = pow(a, d, n); ok = x in (1, n-1)
        for _ in range(e-1): x = x*x % n; ok |= x == n-1
        if not ok: return False
    return True
def setup(N):
    global p, w, s, W
    p = (2**60//(2*N))*2*N+1
    while not isprime(p): p -= 2*N
    g = 2
    while True:
        w = pow(g, (p-1)//(2*N), p)
        if pow(w, N, p) == p-1 and all(pow(w, 2*N//q, p) != 1 for q in range(2, 2*N+1) if 2*N % q == 0 and isprime(q)): break
        g += 1
    W = [pow(w, j, p) for j in range(2*N)]; s = [(W[j]-W[-j % (2*N)]) % p for j in range(2*N)]        # s_j = 2i sin(pi j/N)
def grid(N, o): return [j for j in range(1, N) if j % 2 == o], [j for j in (0, N) if j % 2 == o]       # o=0: grid I, o=1: grid H
def states(N, o):                            # all levels of a grid: occupation (dict), v, U, P
    it, ze = grid(N, o)
    for occ in itertools.product((0, 1), repeat=N):
        if sum(occ) % 2 == o: continue       # grid I: odd number of particles, grid H: even number
        n = {}
        for i, j in enumerate(it): n[j] = occ[2*i]; n[2*N-j] = occ[2*i+1]
        for i, z in enumerate(ze): n[z] = occ[2*len(it)+i]
        yield n, tuple(n[j]+n[2*N-j]-1 for j in it)+tuple(2*n[z]-1 for z in ze), sum((n[j]-n[2*N-j])*s[j] for j in it) % p, sum(j*x for j, x in n.items()) % (2*N)
def zerosub(t):                              # does a nonempty subset of the signed sines add up to zero?
    sub = [0]
    for x in t:
        new = [(y+x) % p for y in sub]
        if 0 in new: return True
        sub += new
    return False
def canon(v): return max(v, tuple(-x for x in v))
def half_choices(N, o, rmax):                # usable T by u-type items: yields (number of v-type items, P, U, number of zero mode choices)
    it, ze = grid(N, o); n = len(it)
    for r in range(0, min(rmax, n-(2 if N % 2 == 0 else 0))+1):
        for I in itertools.combinations(it, r):
            for sg in itertools.product((1, -1), repeat=r):
                t = [a*s[j] % p for a, j in zip(sg, I)]
                if zerosub(t): continue
                for z in itertools.product((0, 1), repeat=len(ze)):
                    if (r+sum(z)) % 2 != o: yield n-r, (sum(a*j for a, j in zip(sg, I))+sum(a*q for a, q in zip(z, ze))) % (2*N), sum(t) % p
def blocks(N, o):                            # size of the largest block: only u-type items matter (v-type items remove u-type items)
    it, ze = grid(N, o); best = 1; n = len(it); pp = np.int64(p)
    # a block with v-type items is a block of a smaller set of u-type items; adding equal signs on the v-type items embeds it in a block without them
    U = np.zeros(1, np.int64); P = np.zeros(1, np.int64)
    for j in it: U = np.concatenate([(U+s[j]) % pp, (U-s[j]) % pp]); P = np.concatenate([(P+j) % (2*N), (P-j) % (2*N)])
    k = np.lexsort((P, U)); U = U[k]; P = P[k]; ch = np.flatnonzero((np.diff(U) != 0) | (np.diff(P) != 0)); return int(np.diff(np.concatenate([[-1], ch, [len(U)-1]])).max())
def squares(N, rng):                         # random J, h, gamma such that A^2+B^2 is a square for all items of both grids
    while True:
        J, h, g = (rng.randrange(1, p) for _ in range(3)); L = {}; E = {}
        for j in range(N+1):
            A = (2*J*(W[j]+W[-j % (2*N)])-2*h) % p; iB = 2*g*s[j] % p
            if j % N == 0: L[j] = A; E[j] = 1; continue
            x = (A*A-iB*iB) % p
            if x == 0 or pow(x, (p-1)//2, p) != 1: break
            r = sqrt(x); L[j] = L[2*N-j] = r; E[j] = (A+iB)*pow(r, -1, p) % p; E[2*N-j] = pow(E[j], -1, p)
        else: return L, E
def sqrt(a):                                 # Cipolla
    t = 1
    while pow((t*t-a) % p, (p-1)//2, p) != p-1: t += 1
    d = (t*t-a) % p; x, y, u, v, e = 1, 0, t, 1, (p+1)//2
    while e:
        if e & 1: x, y = (x*u+y*v*d) % p, (x*v+y*u) % p
        u, v = (u*u+v*v*d) % p, 2*u*v % p; e >>= 1
    assert x*x % p == a and y == 0; return x
PERM = [(math.prod(1 if a < b else -1 for a, b in itertools.combinations(q, 2)), q) for q in itertools.permutations(range(4))]
def second_order(N, n, D, L, E, cache):      # h_X at D without the part that is equal in the whole block; changes of four modes with a nonzero D-coefficient
    lab = list(n); r = 0
    for c in itertools.combinations(lab, 4):
        sg = [2*n[j]-1 for j in c]
        if sum(a*j for a, j in zip(sg, c)) % (2*N): continue
        S = sum(a*s[j] for a, j in zip(sg, c)) % p
        assert (S == 0) == any((a*i+b*j) % (2*N) == 0 for (a, i), (b, j) in itertools.combinations(list(zip(sg, c)), 2))   # zero modulo p only if zero
        if S == 0: continue
        key = (c, tuple(sg))
        if key not in cache:
            k = [a*j % (2*N) for a, j in zip(sg, c)]; f = fb = 0
            for e, (a, b, x, y) in PERM:     # A_x B_x A_(x+1) B_(x+1): modes a, b, x, y
                t = e*sg[b]*sg[y]; f += t*W[(k[x]+k[y]) % (2*N)]*E[k[a]]*E[k[x]]; fb += t*W[-(k[x]+k[y]) % (2*N)]*E[-k[a] % (2*N)]*E[-k[x] % (2*N)]
            cache[key] = f*fb % p            # N^2 |f|^2 (the common phase exp(i sum phi) is removed)
        M = sum(a*L[j] for a, j in zip(sg, c)); den = (M+D*S) % p; assert den
        r += cache[key]*pow(den, -1, p)
    return r % p
def small(N, control):
    rng = random.Random(N); L, E = squares(N, rng); out = []
    for o in (0, 1):
        us = defaultdict(list); blk = defaultdict(list)
        it, ze = grid(N, 1-o)
        for n, v, U, P in states(N, 1-o):
            nv = sum(1 for x in v[:len(it)] if x)
            if N % 2 == 0 and nv < 2: continue
            if not zerosub([(n[j]-n[2*N-j])*s[j] for j in it if n[j] != n[2*N-j]]): us[P].append((canon(v), U, n))
        for n, v, U, P in states(N, o): blk[v, U, P].append(n)
        stuck = 0; pairs = 0; bad = 0; free = lambda n: sum(L[j] for j, x in n.items() if x); cache = {}; memo = {}
        for (v, U, P), B in blk.items():
            if (P, U) not in memo: memo[P, U] = len({a for a, b, _ in us[P] if b != U})
            if memo[P, U] < 4: stuck += len(B); continue
            if len(B) == 1: continue
            pairs += len(B)*(len(B)-1)//2; good = set()
            for vc, UT, nT in us[P]:         # D_T: E_a = E_T, energies sum n_j (Lam_j + D s_j), D = 4D/(2i)
                if UT == U or vc in good: continue
                D = (free(nT)-free(B[0]))*pow(U-UT, -1, p) % p
                h = [second_order(N, n, 0 if control else D, L, E, cache) if not control else 0 for n in B]
                if len(set(h)) == len(h): good.add(vc)
                if len(good) == 4: break
            bad += len(good) < 4
        out.append(f"grid {'IH'[o]}: blocks {len(blk)}, largest {max(map(len, blk.values()))}, pairs in blocks {pairs}, blocks without 4 good T {bad}, levels without 4 usable T {stuck}")
    return out
def count(N):
    out = []; K2 = N*(N-1)*(N-2)//6          # 2K
    T = {}
    for o in (0, 1):
        R = defaultdict(lambda: defaultdict(int))
        for nv, P, U in half_choices(N, o, 4): R[P][U] += 2**nv
        T[o] = R
    for o in (0, 1):
        B = blocks(N, o); R = T[1-o]; h = 2 if (o == 1 and N % 2 == 0) else 1
        want = {P for P in range(2*N) if P % 2 == 0}; assert set(R) == want                             # total momenta are multiples of 2 pi/N
        m = min((sum(c.values())-max(c.values()))//h for c in R.values()); need = (B-1)*(K2-1)
        out.append(f"grid {'IH'[o]}: largest block {B}, different D_T at least {m}, minus 96, needed more than {need}: {'ok' if m-96 > need else 'NOT ENOUGH'}")
    return out
if __name__ == "__main__":
    lo, hi = map(int, sys.argv[1:3]); control = len(sys.argv) > 3
    for N in range(lo, hi+1):
        t0 = time.time(); setup(N); o = small(N, control) if N <= 16 else count(N)
        print(f"N={N} "+" | ".join(o)+f"  [{time.time()-t0:.0f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB]", flush=True)

"""Program E: the same claims as program D, with other methods and no common code.  usage: program_e.py certificates [KAPPA ...] | cells
Cartesian derivatives of v up to order five; only the three that the Euler-Lagrange equation and its first derivatives fix are eliminated. The divergence d/dx Re G + d/dy Im G is formed by the chain rule.
The identity P = sum of m* Q m is tested at 18 random points modulo three primes above 2^61: a false identity passes one test with probability below 2^-50. (Programs D and F prove the identity itself.)
Positive definiteness: exact integer congruence W Q W^T with a rounded inverse Cholesky factor W, then diagonal dominance.
Gyroids: values on a grid modulo primes and the Chinese remainder theorem; space group with exact phases."""
import os, sys, json, random
from fractions import Fraction as F
from math import comb, lcm
import numpy as np
from flint import fmpz_mat
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json')))
def prime(n):
    if n % 2 == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def dominant(g):                      # g: lower triangle of rationals. True only if g is positive definite
    n = len(g); L = 1
    for r in g:
        for x in r: L = lcm(L, x.denominator)
    A = [[int(g[max(i, j)][min(i, j)] * L) for j in range(n)] for i in range(n)]
    try: W = np.linalg.inv(np.linalg.cholesky(np.array([[float(F(x, L)) for x in r] for r in A])))
    except np.linalg.LinAlgError: return False, None
    W = fmpz_mat([[int(round(x * 2 ** 40)) for x in r] for r in W]); assert W.det() != 0; Z = (W * fmpz_mat(A) * W.transpose()).tolist()
    m = min(F(int(Z[i][i]) - sum(abs(int(Z[i][j])) for j in range(n) if j != i), L * 2 ** 80) for i in range(n)); return m > 0, float(m)
def check(C, D, seed=20261223):
    kap, t, mu, c = (F(C[x]) for x in ('kappa', 't', 'mu', 'c')); names = D['variables']; nv = len(names); rnd = random.Random(seed); p = 2 ** 61 + 21; same = True; pts = 0
    cj = [names.index(n[:-1]) if n.endswith('c') else (names.index(n + 'c') if n + 'c' in names else i) for i, n in enumerate(names)]; grams = [[[F(x) for x in r] for r in g] for g in C['gram']]
    for _ in range(3):
        p += 4
        while not prime(p): p += 4    # p = 1 mod 4, so that -1 has a square root I
        I = next(z for z in (pow(a, (p - 1) // 4, p) for a in range(2, 99)) if z * z % p == p - 1); R = lambda x: x.numerator % p * pow(x.denominator, -1, p) % p; h = R(F(1, 2)); s6 = R(F(1, 6)); K, T, M = R(1 / kap), R(t), R(mu)
        G = [(tuple(m), R(F(v))) for m, v in zip(D['field_monomials'], C['field'])]; B = [([tuple(m) for m in b['monomials']], [[R(g[max(i, j)][min(i, j)]) for j in range(len(g))] for i in range(len(g))]) for b, g in zip(D['blocks'], grams)]
        for _ in range(6):
            u = {(a, b): rnd.randrange(p) for a in range(6) for b in range(6 - a) if b <= 3}; U = u[0, 0]; lap = lambda a, b: u[a + 2, b] + u[a, b + 2]; f1 = (T * U - U * U * h + U * U % p * U * s6) % p; f2 = (T - U + U * U * h) % p
            u[0, 4] = (-2 * lap(0, 0) - U - (f1 + M) * K - 2 * u[2, 2] - u[4, 0]) % p; u[1, 4] = (-2 * lap(1, 0) - u[1, 0] - f2 * u[1, 0] * K - 2 * u[3, 2] - u[5, 0]) % p; u[0, 5] = (-2 * lap(0, 1) - u[0, 1] - f2 * u[0, 1] * K - 2 * u[2, 3] - u[4, 1]) % p
            def val(nm, dx, dy):      # value of a variable, or of its derivative in x or y
                n = int(nm[1]); e = I if nm.endswith('c') else p - I; s = 0
                for k in range(n + 1): a, b = n - k + dx, k + dy; s += comb(n, k) * pow(e, k, p) * (u[a, b] if nm[0] == 'w' else u[a + 2, b] + u[a, b + 2] + u[a, b])
                return s % p
            X, XX, XY = ([val(n, *q) for n in names] for q in ((0, 0), (1, 0), (0, 1)))
            def ev(m, W):
                r = 1
                for x, k in zip(W, m):
                    if k: r = r * pow(x, k, p) % p
                return r
            def grad(W, WX, WY):
                gx = gy = 0
                for m, v in G:
                    for i, k in enumerate(m):
                        if k: q = list(m); q[i] -= 1; z = v * k % p * ev(q, W) % p; gx += z * WX[i]; gy += z * WY[i]
                return gx % p, gy % p
            sw = lambda W: [W[cj[i]] for i in range(nv)]; gx, gy = grad(X, XX, XY); hx, hy = grad(sw(X), sw(XX), sw(XY)); div = ((gx + hx) * h + (gy - hy) * h * pow(I, -1, p)) % p; r0 = (lap(0, 0) + U) % p
            left = (R(kap / 2) * r0 * r0 + T * h * U * U - U * U % p * U * s6 + U * U % p * U % p * U * R(F(1, 24)) + M * U - R(c) + div) % p; right = 0; Y = sw(X)
            for ms, g in B:
                a = [ev(m, X) for m in ms]; b = [ev(m, Y) for m in ms]
                for i in range(len(ms)): right += b[i] * (sum(x * y for x, y in zip(g[i], a)) % p)
            same &= (left - right) % p == 0; pts += 1
    low = []
    for b, g in zip(D['blocks'], grams):
        ok, m = dominant(g)
        if not ok: return False, 'block of charge %d is not positive definite%s' % (b['charge'], '' if same else ', and the identity fails')
        low.append(m)
    return same, 'identity at %d points, diagonal dominance at least %.3f' % (pts, min(low)) if same else 'the identity fails at a random point'
def energy(T):
    c = {tuple(h): v for h, v in T['coef']}; D, g = T['den'], F(T['g']); H = max(abs(x) for h in c for x in h); N = 4 * H + 4; S = sum(abs(v) for v in c.values()); M = 1; r3 = r4 = 0; p = (2 ** 30 // N) * N + 1
    while M < 4 * S ** 4:             # power sums of the values on an N^3 grid modulo p = 1 mod N
        p -= N
        if not prime(p): continue
        z = next(z for z in (pow(a, (p - 1) // N, p) for a in range(2, 300)) if all(pow(z, N // q, p) != 1 for q in range(2, N + 1) if N % q == 0)); E = np.array([[pow(z, i * h % N, p) for i in range(N)] for h in range(-H, H + 1)], dtype=np.int64); A = np.zeros((2 * H + 1,) * 3, dtype=np.int64)
        for h, v in c.items(): A[h[0] + H, h[1] + H, h[2] + H] = v % p
        for ax in range(3):
            A = np.moveaxis(A, ax, 0); B = np.zeros((N,) + A.shape[1:], dtype=np.int64)
            for r in range(2 * H + 1): B = (B + E[r].reshape(N, 1, 1) * A[r][None] % p) % p
            A = np.moveaxis(B, 0, ax)
        q = A * A % p; inv = pow(N ** 3, -1, p); s3 = int((q * A % p).sum()) % p * inv % p; s4 = int((q * q % p).sum()) % p * inv % p
        k = (s3 - r3) * pow(M, -1, p) % p; r3 += M * k; k = (s4 - r4) * pow(M, -1, p) % p; r4 += M * k; M *= p
    if r3 > M // 2: r3 -= M
    n2 = lambda h: sum(x * x for x in h); return sum(F(v * v, D * D) * (g * n2(h) - 1) ** 2 for h, v in c.items()) / 2, sum(F(v * v, D * D) for v in c.values()) / 2, F(r3, 6 * D ** 3), F(r4, 24 * D ** 4)
Q = F(1, 4); GEN = [((1, 0, 0, 0, 1, 0, 0, 0, 1), (2 * Q,) * 3), ((-1, 0, 0, 0, -1, 0, 0, 0, 1), (2 * Q, 0, 2 * Q)), ((-1, 0, 0, 0, 1, 0, 0, 0, -1), (0, 2 * Q, 2 * Q)), ((0, 0, 1, 1, 0, 0, 0, 1, 0), (0, 0, 0)), ((0, 1, 0, 1, 0, 0, 0, 0, -1), (3 * Q, Q, Q)), ((-1, 0, 0, 0, -1, 0, 0, 0, -1), (0, 0, 0))]
def symmetric(T):                     # generators x -> Rx + s of Ia-3d (No. 230): coefficient at hR = exp(2 pi i h.s) times coefficient at h
    c = {tuple(h): v for h, v in T['coef']}
    for R, s in GEN:
        for h, v in c.items():
            ph = sum(a * b for a, b in zip(h, s)) % 1; k = tuple(sum(h[i] * R[3 * i + j] for i in range(3)) for j in range(3))
            if ph not in (0, F(1, 2)) or c.get(k) != (v if ph == 0 else -v): return False
    return True
if __name__ == '__main__':
    D = load('certificates-2'); al = True
    if sys.argv[1] == 'certificates':
        L = [C for C in D['certificates'] if not sys.argv[2:] or C['kappa'] in sys.argv[2:]]
        for C in L: ok, m = check(C, D); al &= ok; print('corner kappa', C['kappa'], 't', C['t'], 'mu', C['mu'], 'c', C['c'], 'PROVED' if ok else 'NOT PROVED', '|', m, flush=True)
        print('RESULT program E certificates of the second kind, %d corners' % len(L), 'OK' if al and L else 'FAIL')
    else:
        X = load('gyroids'); bound = {(C['kappa'], C['t']): F(C['c']) for C in D['certificates']}
        for z in load('cells-2'):
            T = X[z['crystal']]; e1, e2, s3, s4 = energy(T); sy = T['group'] == 'Ia-3d' and symmetric(T); m = [bound[k, t] - F(k) * e1 - F(t) * e2 + s3 - s4 for k, t in z['corners']]; ok = sy and len(m) == 4 and min(m) > 0; al &= ok
            print('crystal', z['crystal'], 'E1', e1, 'E2', e2, 'S3', s3, 'S4', s4); print('  group Ia-3d', sy, 'smallest c - e = %.5f' % float(min(m)), 'OK' if ok else 'FAIL', flush=True)
        print('RESULT program E cells', 'OK' if al else 'FAIL')

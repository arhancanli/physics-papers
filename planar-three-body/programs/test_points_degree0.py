"""True size of the degree-0 defect X(Phi_0)-Theta_0 d Phi_0 at random angles, 60 digits; no code of chain 1 or chain 2, no truncation, no approximate inverse.
Coefficients are exact (2^-120), phases are integers 2^-200; slab by slab in the first index, below 100 MB.   usage: python test_points_degree0.py family.bin 20 20261224"""
import sys, random, resource, time
import numpy as np, mpmath as mp
mp.mp.prec = 260
t0 = time.time(); fn, NQ, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
f = open(fn, 'rb'); rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
FB, cnt = [], []
for d in range(4):
    q = rd(4); FB.append(q[:3]); cnt.append(q[3]); rd(4 * q[3])
TH = [rd(4 * c) for c in cnt]
mu = rd(2); rd(2); base = f.tell()
om = [mp.ldexp(mp.mpf(x << 8), -120) for x in TH[0]]; mu = [mp.ldexp(mp.mpf(x), -120) for x in mu]
K, U, P = FB[0]; sl = (2 * U + 1) * (2 * P + 1); S = 200; rng = random.Random(seed)
ang = [[mp.mpf(rng.getrandbits(80)) / 2 ** 80 for _ in range(3)] for _ in range(NQ)]
toi = lambda x: int(mp.nint(mp.ldexp(x, S)))
def table(M, l):  # integers cos, sin of 2 pi n a, n=-M..M, one column per angle
    c = np.empty((2 * M + 1, NQ), object); s = c.copy()
    for j in range(NQ):
        for n in range(-M, M + 1):
            z = mp.expjpi(2 * n * ang[j][l]); c[n + M, j] = toi(z.real); s[n + M, j] = toi(z.imag)
    return c, s
tk, tu, tp = table(K, 0), table(U, 1), table(P, 2)
nu = np.arange(-U, U + 1).astype(object).reshape(-1, 1); npp = np.arange(-P, P + 1).astype(object).reshape(-1, 1)
val, der = [], []
for c in range(4):
    f.seek(base + 16 * (2 * K + 1) * sl * c); V = [[mp.mpc(0)] * NQ for _ in range(4)]  # sums with weight 1, k, u, p
    acc = [[np.zeros(NQ, object), np.zeros(NQ, object)] for _ in range(4)]
    for k in range(-K, K + 1):
        r = np.frombuffer(f.read(16 * sl), np.uint64).reshape(-1, 2)
        if not r.any(): continue
        a = np.array([(h << 64) + l for h, l in zip(r[:, 1].astype(np.int64).tolist(), r[:, 0].tolist())], object).reshape(2 * U + 1, 2 * P + 1)
        A = [a.dot(tp[0]), a.dot(tp[1])]; B = [a.dot(tp[0] * npp), a.dot(tp[1] * npp)]
        cu, su = tu
        def rot(x, w=None):
            C, D = (cu, su) if w is None else (cu * w, su * w)
            return (x[0] * C - x[1] * D).sum(0) >> S, (x[0] * D + x[1] * C).sum(0) >> S
        s0, su_, sp = rot(A), rot(A, nu), rot(B)
        ck, sk = tk[0][k + K], tk[1][k + K]
        for q, z, w in ((0, s0, 1), (1, s0, k), (2, su_, 1), (3, sp, 1)):
            acc[q][0] = acc[q][0] + w * (z[0] * ck - z[1] * sk); acc[q][1] = acc[q][1] + w * (z[0] * sk + z[1] * ck)
    fac = mp.mpc(0, 1) if c > 1 else mp.mpc(1)
    Z = [[fac * mp.mpc(mp.ldexp(mp.mpf(acc[q][0][j]), -120 - 2 * S), mp.ldexp(mp.mpf(acc[q][1][j]), -120 - 2 * S)) for j in range(NQ)] for q in range(4)]
    val.append(Z[0]); der.append([mp.mpc(0, 1) * (om[0] * Z[1][j] + om[1] * Z[2][j] + om[2] * Z[3][j] + om[3] * Z[0][j]) for j in range(NQ)])
g = lambda x: x / abs(x) ** 3
mx = [mp.mpf(0)] * 4; ms = [mp.mpf(0)] * 4
for j in range(NQ):
    x1, x2, u1, u2 = [val[c][j] for c in range(4)]; cm = mu[0] * u1 + mu[1] * u2; G = g(x1 - x2)
    e = [u1 + cm, u2 + cm, -g(x1) - mu[1] * G, -g(x2) + mu[0] * G]
    r = [abs(e[c] - der[c][j]) for c in range(4)]
    mx = [max(p, q) for p, q in zip(mx, r)]; ms = [p + q * q for p, q in zip(ms, r)]
    if j < 4: print('angle %d: |defect| x1 x2 u1 u2' % j, *[mp.nstr(v, 4) for v in r], '| |x1-x2|', mp.nstr(abs(x1 - x2), 8))
print('largest of %d points' % NQ, *[mp.nstr(v, 4) for v in mx]); print('root mean square  ', *[mp.nstr(mp.sqrt(v / NQ), 4) for v in ms])
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
print('RESULT points done, seed %d, %.0f s, %.0f MB' % (seed, time.time() - t0, m))

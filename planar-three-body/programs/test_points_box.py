"""Test that tries to refute the bounds of chain1_final.py: at random angles and at random corners of the box the matrix Pi D - 1, the vector Pi E and the displacement are computed directly
(mpmath, 50 digits, the full force, no series in I, no norms) and compared with kappa, eta and C10. It proves nothing.

usage: python test_points_box.py family.bin scale.txt out.json (written by chain1_final.py) number_of_points seed"""
import sys, json, itertools, random, numpy as np, mpmath as mp
mp.mp.dps = 50
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
Bx, ex = [], []
for d in range(4):
    h = rd(4)
    v = rd(4 * h[3])
    Bx.append(h[:3])
    ex.append([tuple(v[4 * i:4 * i + 4]) for i in range(h[3])])
TH = [[[mp.mpf(x) / 2**112 for x in rd(4)] for a in ex[d]] for d in range(4)]
mu = [mp.mpf(x) / 2**120 for x in rd(2)]
m = [mp.mpf(x) / 2**120 for x in rd(2)]
pos = f.tell()
t = json.load(open(sys.argv[3]))['box']
r = [mp.mpf(x) for x in [z for z in open(sys.argv[2]) if z[0] != '#'][0].split()]
rnd = random.Random(int(sys.argv[5]))
S = 170
worst = {}
def chk(name, raw, bound):
    q = float(abs(raw) / mp.mpf(bound))
    worst[name] = max(worst.get(name, 0.), q)
g = lambda x: x / abs(x)**3
om = lambda a, b: mp.fsum(m[j] * (mp.conj(a[j]) * b[2 + j] - mp.conj(a[2 + j]) * b[j]).real for j in (0, 1))
for pt in range(int(sys.argv[4])):
    th = [2 * mp.pi * mp.mpf(rnd.getrandbits(120)) / 2**120 for _ in range(3)]
    f.seek(pos)
    val, der = {}, {}
    for d in range(4):
        sh = [2 * q + 1 for q in Bx[d]]
        n = sh[0] * sh[1] * sh[2]
        E = [[mp.expjpi(k * th[a] / mp.pi) for k in range(-q, q + 1)] for a, q in enumerate(Bx[d])]
        E = [[np.array([int(mp.nint(getattr(x, w) * 2**S)) for x in e], object) for w in ('real', 'imag')] for e in E]
        kk = [np.array(list(range(-q, q + 1)), object) for q in Bx[d]]
        for i, a in enumerate(ex[d]):
            if a[3] and d != 1:           # only Phi_1 is needed with I_4 (row N_4)
                f.seek(64 * n, 1)
                continue
            val[a], der[a] = [], []
            for c in range(4):
                raw = np.frombuffer(f.read(16 * n), np.uint64).reshape(-1, 2)
                nz = np.flatnonzero(raw.any(1))
                A = np.zeros(n, object)
                A[nz] = [(x << 64) + y for x, y in zip(raw[nz, 1].astype(np.int64).tolist(), raw[nz, 0].tolist())]
                def full(w):
                    T = [[z * kk[b] for z in E[b]] if b == w else E[b] for b in range(3)]
                    X = A.reshape(-1, sh[2])
                    p, q = X.dot(T[2][0]), X.dot(T[2][1])
                    for b in (1, 0):
                        p, q = (p >> S).reshape(-1, sh[b]), (q >> S).reshape(-1, sh[b])
                        p, q = p.dot(T[b][0]) - q.dot(T[b][1]), p.dot(T[b][1]) + q.dot(T[b][0])
                    return mp.mpc(int(p[0]), int(q[0])) / mp.mpf(2)**(S + 120)
                u = mp.mpc(0, 1)**(c // 2)
                y = u * full(None)
                val[a].append(y)
                der[a].append([1j * u * full(w) for w in range(3)] + [1j * y])
    z0 = (0, 0, 0, 0)
    unit = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for corner in range(4):
        # scaled variables J = 2^15 I in the box b; J_4 = 0
        J = [mp.mpf(t['b'][i]) * (rnd.choice((-1, 1)) if corner else mp.mpf(rnd.randint(-1000, 1000)) / 1000) for i in range(3)] + [mp.mpf(0)]
        pw = lambda a: mp.fprod(J[i]**a[i] for i in range(4))
        def dpw(a, j):
            if not a[j]: return mp.mpf(0)
            b = list(a)
            b[j] -= 1
            return a[j] * pw(b)
        use = [a for a in val if not a[3]]
        P = [mp.fsum(val[a][c] * pw(a) for a in use) for c in range(4)]
        dT = [[mp.fsum(der[a][c][l] * pw(a) for a in use) for c in range(4)] for l in range(4)]
        dJ = [[mp.fsum(val[a][c] * dpw(a, j) for a in use) for c in range(4)] for j in range(3)]
        G = [P[0], P[1], -P[2] / 2, -P[3] / 2]
        Th = [mp.fsum(TH[d][i][l] * pw(a) for d in range(4) for i, a in enumerate(ex[d])) for l in range(4)]
        X = [P[2] + mu[0] * P[2] + mu[1] * P[3], P[3] + mu[0] * P[2] + mu[1] * P[3], -g(P[0]) - mu[1] * g(P[0] - P[1]), -g(P[1]) + mu[0] * g(P[0] - P[1])]
        Er = [X[c] - mp.fsum(Th[l] * dT[l][c] for l in range(4)) for c in range(4)]
        L = [[der[z0][c][l] for c in range(4)] for l in range(4)]
        N = [[2**15 * val[unit[j]][c] for c in range(4)] for j in range(4)]      # derivative with respect to I_j
        s15 = mp.mpf(2)**15
        row = lambda v: [-om(N[i], v) for i in range(4)] + [s15 * (om(L[j], v) - r[j] * om(L[3], v)) for j in range(3)] + [s15 * r[3] * om(L[3], v)]
        cols = dT + dJ + [[x / s15 for x in G]]
        for c, v in enumerate(cols):
            for i, y in enumerate(row(v)): chk('kappa (%s,%s)' % ('angle' if i < 4 else 'I' if i < 7 else 's', 'angle' if c < 4 else 'I' if c < 7 else 's'), y - (i == c), t['kappa'][i][c])
        for i, y in enumerate(row(Er)): chk('eta ' + ('angle' if i < 4 else 'I' if i < 7 else 's'), y, t['eta'][i])
        lam = mp.exp(mp.mpf(t['b'][3]) / 2**15)
        for c in range(4): chk('displacement', lam**(1 if c < 2 else mp.mpf(-1) / 2) * P[c] - val[z0][c], t['displacement'][c])
        # the symmetry itself: X(S z) = lam^(-3/2) S X(z)
        Q = [lam * P[0], lam * P[1], P[2] / mp.sqrt(lam), P[3] / mp.sqrt(lam)]
        XQ = [Q[2] + mu[0] * Q[2] + mu[1] * Q[3], Q[3] + mu[0] * Q[2] + mu[1] * Q[3], -g(Q[0]) - mu[1] * g(Q[0] - Q[1]), -g(Q[1]) + mu[0] * g(Q[0] - Q[1])]
        sym = max(abs(XQ[c] - lam**(mp.mpf(-3) / 2) * (lam if c < 2 else 1 / mp.sqrt(lam)) * X[c]) for c in range(4))
        assert sym < mp.mpf(10)**-45
print('largest raw/bound:', ' | '.join('%s %.2g' % x for x in sorted(worst.items())))
print('RESULT test at points', 'OK' if max(worst.values()) <= 1 else 'VIOLATED', sys.argv[4], 'random angles, 4 points of the box each')

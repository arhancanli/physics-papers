"""Chain 1, test of the one-sided bounds: raw values of the defects at random angles and actions against the bounds of chain1_defects. Python integers (2^-160) and mpmath (45 digits), own Taylor series.

usage: python chain1_points.py family.bin LOG0,LOG1,LOG2,LOG3,LOG4 number_of_points seed     every ratio raw/bound must be at most 1"""
import sys, itertools, random, numpy as np, mpmath as mp
mp.mp.dps = 45
mon = [[a for a in itertools.product(range(n + 1), repeat=4) if sum(a) == n] for n in range(5)]
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
Bx = []
ex = []
for d in range(4):
    h = rd(4)
    v = rd(4 * h[3])
    Bx.append(h[:3])
    ex.append([tuple(v[4 * i:4 * i + 4]) for i in range(h[3])])
TH = [[[mp.mpf(x) / 2 ** 112 for x in rd(4)] for a in ex[d]] for d in range(4)]
mu = [mp.mpf(x) / 2 ** 120 for x in rd(2)]
m = [mp.mpf(x) / 2 ** 120 for x in rd(2)]
pos0 = f.tell()
bd = {}
for n, fn in enumerate(sys.argv[2].split(',')):
    for s in open(fn):
        t = s.split()
        if t and t[0] == 'E' and (int(t[1]) == n):
            bd['E', tuple(map(int, t[2:6]))] = [float.fromhex(x) for x in t[6:]]
        elif t and n == 4 and (t[0] == 'C4' and len(t) == 7 and (t[1] in '0123') or t[0] == 'C2'):
            bd[t[0], int(t[1]), tuple(map(int, t[2:6]))] = float.fromhex(t[6])
        elif t and n == 4 and (t[0] in ('LN', 'LL', 'NN')):
            bd[t[0], int(t[1]), int(t[2])] = float.fromhex(t[3])
rnd = random.Random(int(sys.argv[4]))
worst = {}
for pt in range(int(sys.argv[3])):
    th = [2 * mp.pi * mp.mpf(rnd.getrandbits(100)) / 2 ** 100 for _ in range(3)]
    J = [mp.mpf(rnd.randint(-1000, 1000)) / 1000 for _ in range(4)]
    S = 160
    val = []
    der = []
    f.seek(pos0)
    for d in range(4):
        K, U, P = Bx[d]
        sh = (2 * K + 1, 2 * U + 1, 2 * P + 1)
        n = int(np.prod(sh))
        tab = []
        for a, q in enumerate((K, U, P)):
            e = [mp.expjpi(k * th[a] / mp.pi) for k in range(-q, q + 1)]
            tab.append([np.array([int(mp.nint(getattr(x, w) * 2 ** S)) for x in e], object) for w in ('real', 'imag')])
        kk = [np.array([k for k in range(-q, q + 1)], object) for q in (K, U, P)]
        V = []
        D = []
        for i in range(len(ex[d])):
            V.append([])
            D.append([])
            for c in range(4):
                raw = np.frombuffer(f.read(16 * n), np.uint64).reshape(-1, 2)
                nz = np.flatnonzero(raw.any(1))
                A = np.zeros(n, object)
                lo = raw[nz, 0].tolist()
                hi = raw[nz, 1].astype(np.int64).tolist()
                A[nz] = [(h << 64) + l for h, l in zip(hi, lo)]
                A = A.reshape(sh)
                # derivative weight on axis w (or None)
                def full(w):
                    X = A.reshape(-1, sh[2])
                    T = [t * kk[2] for t in tab[2]] if w == 2 else tab[2]
                    r, s = (X.dot(T[0]), X.dot(T[1]))
                    for a in (1, 0):
                        T = [t * kk[a] for t in tab[a]] if w == a else tab[a]
                        r = (r >> S).reshape(-1, sh[a]) if a else (r >> S).reshape(1, -1)
                        s = (s >> S).reshape(r.shape)
                        r, s = (r.dot(T[0]) - s.dot(T[1]), r.dot(T[1]) + s.dot(T[0]))
                    return mp.mpc(int(r[0]), int(s[0])) / mp.mpf(2) ** (S + 120)
                u = mp.mpc(0, 1) ** (c // 2)
                y = full(None)
                V[-1].append(u * y)
                D[-1].append([1j * u * full(w) for w in range(3)] + [1j * u * y])
        val.append(V)
        der.append(D)
    pw = lambda a: mp.fprod((J[i] ** a[i] for i in range(4)))
    ser = [[mp.fsum((val[d][i][c] * pw(a) for i, a in enumerate(ex[d]))) for d in range(4)] + [mp.mpf(0)] for c in range(4)]
    dser = [[[mp.fsum((der[d][i][c][l] * pw(a) for i, a in enumerate(ex[d]))) for d in range(4)] + [0] for l in range(4)] for c in range(4)]
    T = [[mp.fsum((TH[d][i][l] * pw(a) for i, a in enumerate(ex[d]))) for d in range(4)] + [0] for l in range(4)]
    mulS = lambda a, b: [mp.fsum((a[i] * b[k - i] for i in range(k + 1))) for k in range(5)]
    con = lambda a: [mp.conj(x) for x in a]
    def g(x):
        s = mulS(x, con(x))
        u = [s[0] ** mp.mpf(-1.5)]
        for k in range(1, 5):
            u.append(mp.fsum(((mp.mpf(-1.5) * j - (k - j)) * s[j] * u[k - j] for j in range(1, k + 1))) / (k * s[0]))
        return mulS(x, u)
    G = [g(ser[0]), g(ser[1]), g([a - b for a, b in zip(ser[0], ser[1])])]
    X = [[ser[2 + j][k] + mu[0] * ser[2][k] + mu[1] * ser[3][k] for k in range(5)] for j in (0, 1)] + [[-G[0][k] - mu[1] * G[2][k] for k in range(5)], [-G[1][k] + mu[0] * G[2][k] for k in range(5)]]
    Er = [[X[c][k] - mp.fsum((T[l][j] * dser[c][l][k - j] for l in range(4) for j in range(k + 1))) for k in range(5)] for c in range(4)]
    def chk(nm, raw, b):
        r = float(abs(raw) / b) if b else 0.0
        worst[nm] = max(worst.get(nm, 0), r)
    for n in range(5):
        for c in range(4):
            chk('C%d %s' % (n, 'x1 x2 u1 u2'.split()[c]), Er[c][n], sum((bd['E', a][c] * float(abs(pw(a))) for a in mon[n])))
    L = [[der[0][0][c][l] for c in range(4)] for l in range(4)]
    om = lambda a, b: mp.fsum((m[j] * (mp.conj(a[j]) * b[2 + j] - mp.conj(a[2 + j]) * b[j]).real for j in (0, 1)))
    N = [val[1][ex[1].index(tuple((int(i == j) for i in range(4))))] for j in range(4)]
    for i in range(4):
        chk('C4 I part', om(L[i], [Er[c][4] for c in range(4)]), sum((bd['C4', i, a] * float(abs(pw(a))) for a in mon[4])))
        for j in range(4):
            chk('LN', om(L[i], N[j]) - (mp.mpf(1) / 2 ** 15 if i == j else 0), bd['LN', i, j])
            if i != j:
                chk('LL', om(L[i], L[j]), bd['LL', i, j])
                chk('NN', om(N[i], N[j]), bd['NN', i, j])
        for q, a in enumerate(ex[2]):
            chk('C2', om(L[i], val[2][q]), bd['C2', i, a])
print('largest raw/bound:', ' | '.join(('%s %.1e' % x for x in worst.items())))
print('RESULT points', 'OK' if max(worst.values()) <= 1 else 'VIOLATED', sys.argv[3], 'points')

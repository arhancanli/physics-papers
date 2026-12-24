"""Chain 2, the same numbers as chain1_scale.py: products by Kronecker substitution on a box, the rest by its norm.

usage: python chain2_scale.py family.bin scale.txt out.json"""
import sys, json, numpy as np
from flint import fmpz_poly, fmpz, fmpq
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
FB, k = [], 0
for d in range(4):
    a = rd(4)
    FB.append(a[:3])
    rd(4 * a[3])
    k += a[3]
rd(4 * k + 2)
m = [fmpq(x, 1) / fmpz(2)**120 for x in rd(2)]
dec = lambda s: fmpq(int(s.replace('.', '')), 10**len(s.split('.')[1]))
*r, rho = [dec(s) for s in [z for z in open(sys.argv[2]) if z[0] != '#'][0].split()]
FB = FB[0]
BX = (40, 20, 10)
one = fmpz(2)**120
cut = tuple(slice(b - s, b + s + 1) for b, s in zip(FB, BX))
def weighted(a, l, s):     # sum |n_l - s| |a| ; l = 3: sum |a|
    if l == 3: return fmpq(int(abs(a).sum()), 1) / one
    o = tuple(i for i in range(3) if i != l)
    h = abs(a).sum(axis=o)
    c = len(h) // 2
    return sum((abs(fmpq(t - c) - s) * int(h[t]) for t in range(len(h))), fmpq(0)) / one
inner, LP, rest = [], [[None] * 4 for _ in range(4)], [[None] * 4 for _ in range(4)]
for q in range(4):
    sh = [2 * b + 1 for b in FB]
    raw = np.frombuffer(f.read(16 * int(np.prod(sh))), np.uint8).reshape(-1, 16)
    v = np.zeros(len(raw), object)
    i = np.flatnonzero(raw.any(1))
    v[i] = [int.from_bytes(raw[t].tobytes(), 'little', signed=True) for t in i]
    v = v.reshape(sh)
    for l in range(4): LP[l][q] = weighted(v, l, r[l] if l < 3 else 0)
    inner.append(v[cut].copy())
    v[cut] = 0
    for l in range(4): rest[l][q] = weighted(v, l, r[l] if l < 3 else 0)
    del v, raw
W = [4 * b + 1 for b in BX]
def poly(a):               # integer array on the box -> polynomial
    z = np.zeros((a.shape[0], W[1], W[2]), object)
    z[:, :a.shape[1], :a.shape[2]] = a
    return fmpz_poly(z.ravel().tolist())
def corr(a, b):            # coefficients of conj(a) b on the double box
    c = (poly(a[::-1, ::-1, ::-1]) * poly(b)).coeffs()
    z = np.zeros(W[0] * W[1] * W[2], object)
    z[:len(c)] = [int(x) for x in c]
    return z.reshape(W)
nn = np.meshgrid(*[np.arange(-b, b + 1) for b in BX], indexing='ij')
Q = []
for l in range(4):
    num, den = (int(r[l].p), int(r[l].q)) if l < 3 else (-1, 1)
    w = (nn[l].astype(object) * den - num) if l < 3 else np.ones([2 * b + 1 for b in BX], object)
    tot, off, left = fmpq(0), None, fmpq(0)
    P = []
    for c in (0, 1):
        # conj(i w x) (i u)(-1/2) = -1/2 w x u ; -conj(i w i u) x = + w u x
        P.append((corr(w * inner[c], inner[2 + c]) * -1 + corr(w * inner[2 + c], inner[c]) * 2, m[c]))
        nx, nu = LP[3][c], LP[3][2 + c]
        rx, ru = rest[3][c], rest[3][2 + c]
        left += m[c] * (fmpq(1, 2) * (LP[l][c] * ru + rest[l][c] * nu) + LP[l][2 + c] * rx + rest[l][2 + c] * nx)
    mp, mq = [int(p[1] * one) for p in P]
    y = P[0][0] * mp + P[1][0] * mq
    y = y + y[::-1, ::-1, ::-1]
    unit = 4 * one**3 * den
    c0 = fmpq(int(y[tuple(2 * b for b in BX)]), 1) / unit
    s = fmpq(int(abs(y).sum()), 1) / unit
    v = s + left if l < 3 else rho * (s - abs(c0) + left) + abs(rho * c0 - 1)
    Q.append(v)
    print('l', l, 'mean %.15f bound %.2e, of this outside the box %.1e' % (float(int(c0.p) / int(c0.q)), float(int(v.p) / int(v.q)), float(int(left.p) / int(left.q))))
up = lambda x: -int((-x * one).floor())
json.dump({'B': 120, 'LP': [[up(x) for x in z] for z in LP], 'Q': [up(x) for x in Q], 'r': [str(x) for x in r], 'rho': str(rho)}, open(sys.argv[3], 'w'))
print('RESULT scale chain 2 done')

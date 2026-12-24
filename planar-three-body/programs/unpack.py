"""Data files -> family.bin, the fixed-point file that all other programs read.

usage: python unpack.py DATA_FOLDER OUTPUT [change]

k (torus.npz): the integers V of the theorem, k = 2^-120 V, copied without change.
Phi_1 (frame.npz): integers, coefficient * 2^105.  Phi_2, Phi_3 (degree2.npz, degree3.npz): double-precision numbers h of the
symplectic variables; the coefficient is h/sqrt(m_j), stored as the nearest integer to 2^(120-15d) h/sqrt(m_j) (integer square roots, exact).
So Phi_a is stored times 2^(-15|a|) in units of 2^-120, Theta_a times 2^(-15|a|) in units of 2^-112.

Layout of family.bin (16-byte little-endian signed integers): for d=0..3: K,U,P, number of monomials, exponents;
for d=0..3 and every monomial: Theta (4 numbers); mu1, mu2, m1, m2 (2^-120); then for d=0..3, monomial, component
(x1,x2,u1,u2; velocities are i times real) the coefficients of the modes k=-K..K, u=-U..U, p=-P..P.

change = none (default) or a control: a family that is wrong on purpose (see README).  Memory below 200 MB, about one minute."""
import sys, math, itertools, hashlib, numpy as np
from fractions import Fraction as Q
folder, out = sys.argv[1:3]
change = sys.argv[3] if len(sys.argv) > 3 else 'none'
assert change in ('none', 'freq', 'mass', 'coef', 'theta1', 'phi1', 'phi2', 'phi3', 'phi3b', 'n1x2', 'collide')
BOX = [(94, 50, 26), (66, 36, 20), (48, 28, 16), (37, 20, 13)]
mon = [[a for a in itertools.product(range(n + 1), repeat=4) if sum(a) == n] for n in range(4)]
unit = [tuple(int(i == j) for i in range(4)) for j in range(4)]
C = {}
for line in open(folder + '/constants.txt'):
    t = line.split()
    if t and t[0] != '#':
        num = [Q(float.fromhex(x)) for x in t if '0x' in x]
        C[tuple(t[:len(t) - len(num)])] = sum(num)
w = [C['w%d' % (l + 1),] for l in range(4)]
m = [C['m1',], C['m2',]]
MU = C['MU',]
if change == 'freq': w[0] += Q(1e-12)
if change == 'mass': MU *= 10
if change == 'coef': extra = math.floor(Q(1e-12) * 2**120)
def exact(q, e):
    q = q * 2**e
    assert q.denominator == 1
    return q.numerator
def theta(d, q, a):
    if d == 0: return [exact(v, 112) for v in w]
    if d == 1:
        j = unit.index(a)
        t = [math.floor(C['T1', str(l + 1), str(j + 1)] / 2**15 * 2**112) for l in range(4)]
        if change == 'theta1' and j == 0: t[0] += 2**112 // 2**15 // 10**6
        return t
    return [math.floor(C['T%d' % d, str(l + 1), str(q)] / 2**(15 * d) * 2**112) for l in range(4)]
f = open(out, 'wb')
sha = hashlib.sha256()
def put(b):
    f.write(b)
    sha.update(b)
ints = lambda L: put(b''.join(int(v).to_bytes(16, 'little', signed=True) for v in L))
for d in range(4):
    ints(list(BOX[d]) + [len(mon[d])])
    ints([x for a in mon[d] for x in a])
for d in range(4):
    for q, a in enumerate(mon[d]): ints(theta(d, q, a))
ints([exact(m[0] * MU, 120), exact(m[1] * MU, 120), exact(m[0], 120), exact(m[1], 120)])
def nearest(h, c, d):  # nearest integer to 2^(120-15d) h/sqrt(m_c), h a nonzero double
    n, s = h.as_integer_ratio()
    e = 2 * (121 - 15 * d - (s.bit_length() - 1))
    a, b = n * n * m[c].denominator, m[c].numerator
    v = (math.isqrt((a << e) // b if e >= 0 else a // (b << -e)) + 1) // 2
    return v if n > 0 else -v
def factor(v, a, b): return v + v // 1000 if (a, b) == (1001, 1000) else v * a // b
def largest(z, d):  # position of the largest number of the monomial I_1^d (the last one of degree d), in the symplectic variables
    best = (0., 0, 0)
    for c in range(4):
        p = z['m%d_c%d' % (len(mon[d]) - 1, c)]
        a = abs(np.ascontiguousarray(p.T).view('<f8').ravel()) if p.shape[0] == 8 else big(p) * float(m[c % 2])**.5
        i = int(np.argmax(a))
        best = max(best, (float(a[i]), c, i))
    return best[1:]
def big(p):  # size of the 16-byte integers, floating point
    q = np.ascontiguousarray(p.T).view('<u8').reshape(-1, 2)
    return (q[:, 1] & np.uint64(2**63 - 1)).astype(float) * 2.**64 + q[:, 0].astype(float)
for d, name in enumerate(('torus', 'frame', 'degree2', 'degree3')):
    z = np.load(folder + '/' + name + '.npz')
    n = int(np.prod([2 * b + 1 for b in BOX[d]]))
    K, U, P = BOX[d]
    hit = None
    if change in ('phi%d' % d, 'phi%db' % d) and d: hit = largest(z, d) + ((11, 10) if change.endswith('b') else (1001, 1000),)
    if change == 'collide' and d == 0: hit = (0, int(np.argmax(big(z['m0_c0']))), (183, 100))
    first = [mon[1].index(unit[j]) for j in range(4)]
    for q in range(len(mon[d])):
        for c in range(4):
            planes = z['m%d_c%d' % (q, c)]
            if d < 2:  # sign and size, 16 bytes
                a = np.ascontiguousarray(planes.T).view('<u8').reshape(-1, 2)
                neg = (a[:, 1] >> np.uint64(63)).astype(bool)
                lo, hi = a[:, 0], a[:, 1] & np.uint64(2**63 - 1)
                r = np.stack((np.where(neg, ~lo + np.uint64(1), lo), np.where(neg, ~hi + (lo == 0).astype(np.uint64), hi)), 1)
            else:
                h = np.ascontiguousarray(planes.T).view('<f8').ravel()
                r = np.zeros((n, 2), np.uint64)
                nz = np.flatnonzero(h)
                v = [nearest(x, c % 2, d) & (2**128 - 1) for x in h[nz].tolist()]
                r[nz, 0] = np.array([x & (2**64 - 1) for x in v], np.uint64)
                r[nz, 1] = np.array([x >> 64 for x in v], np.uint64)
            change_at = {}
            if hit and q == len(mon[d]) - 1 and c == hit[0]: change_at[hit[1]] = lambda x: factor(x, *hit[2])
            if change == 'coef' and d == 0 and c == 0: change_at[((1 + K) * (2 * U + 1) + U) * (2 * P + 1) + P] = lambda x: x + extra
            for i, g in change_at.items():
                x = int(r[i, 0]) + (int(r[i, 1]) << 64)
                x = g(x - (x >> 127 << 128)) & (2**128 - 1)
                r[i] = (x & (2**64 - 1), x >> 64)
            if change == 'n1x2' and d == 1:
                r = np.stack((r[:, 0] << np.uint64(1), (r[:, 1] << np.uint64(1)) | (r[:, 0] >> np.uint64(63))), 1)
            put(r.astype('<u8').tobytes())
print('sha256 of family.bin', sha.hexdigest())
print('RESULT unpack done, change:', change)

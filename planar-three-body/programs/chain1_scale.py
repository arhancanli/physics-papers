"""Chain 1, check C11: norms of the components of L_j - r_j L_4 and of the pairings with G K, G(x,u) = (x, -u/2). scale.txt: the constants r_1, r_2, r_3, rho (data/scale.txt).
Python integers; the products are sums over pairs of the larger modes, everything left out is counted.

usage: python chain1_scale.py family.bin scale.txt > chain1_scale.log      lines: LP j four norms ; Q j bound of |<L_j - r_j L_4, G K>| (j = 0, 1, 2), of |rho <L_4, G K> - 1| (j = 3)"""
import sys, math, numpy as np
from fractions import Fraction as F
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
B, c = None, 0
for d in range(4):
    h = rd(4)
    B = B or h[:3]
    rd(4 * h[3])
    c += h[3]
rd(4 * c + 2)
m = [F(x, 2**120) for x in rd(2)]
t = [s for s in open(sys.argv[2]) if s[0] != '#'][0].split()
r, rho = [F(x) for x in t[:3]], F(t[3])
RD = 10**15
Ri = [int(x * RD) for x in r]
assert all(F(a, RD) == b for a, b in zip(Ri, r))
def hexup(q):  # double not below the rational number q
    x = float(q)
    while F(x) < q: x = math.nextafter(x, math.inf)
    return x.hex()
sh = [2 * b + 1 for b in B]
CUT = 2**120 // 10**8    # modes below 1e-8 are left out of the products
modes, norm, lost, wnorm, wlost = [], [], [], [], []   # w: with the weights |n_j - r_j| (j < 3) and 1
for q in range(4):
    raw = np.frombuffer(f.read(16 * sh[0] * sh[1] * sh[2]), np.uint64).reshape(-1, 2)
    nz = np.flatnonzero(raw.any(1))
    v = np.array([(h << 64) + l for h, l in zip(raw[nz, 1].astype(np.int64).tolist(), raw[nz, 0].tolist())], object)
    n = np.stack(np.unravel_index(nz, sh), 1) - np.array(B)
    a = abs(v)
    big = np.array([x > CUT for x in a.tolist()])
    w = [abs(n[:, j].astype(object) * RD - Ri[j]) for j in range(3)] + [np.full(len(a), RD, object)]
    norm.append(F(int(a.sum()), 2**120))
    lost.append(F(int(a[~big].sum()), 2**120))
    wnorm.append([F(int((a * x).sum()), 2**120 * RD) for x in w])
    wlost.append([F(int((a * x)[~big].sum()), 2**120 * RD) for x in w])
    modes.append((n[big], v[big]))
print('modes used', [len(x[1]) for x in modes], 'l1 norm left out %.1e' % max(lost))
for j in range(4): print('LP', j, *[hexup(wnorm[q][j]) for q in range(4)])
K = [2 * max(int(abs(x[0][:, i]).max()) for x in modes) for i in range(3)]
st = [(2 * K[1] + 1) * (2 * K[2] + 1), 2 * K[2] + 1, 1]
mid = K[0] * st[0] + K[1] * st[1] + K[2]
flat = lambda n: n[:, 0] * st[0] + n[:, 1] * st[1] + n[:, 2]
mi = [int(x * 2**120) for x in m]
for j in range(4):
    # <L, G K> = Re sum m_c (-1/2 w_n Vx_n Vu_n' + w_n Vu_n Vx_n') e^{i(n'-n)}, w_n = n_j - r_j (or 1): twice this sum in units 2^-360/RD
    acc = np.full(2 * mid + 1, 0, object)
    err = F(0)
    for c in (0, 1):
        for p, q, s in ((c, 2 + c, -1), (2 + c, c, 2)):
            (n, v), (n2, v2) = modes[p], modes[q]
            w = (n[:, j].astype(object) * RD - Ri[j]) if j < 3 else np.full(len(v), RD, object)
            g, x = flat(n2) + mid, v2 * (s * mi[c])
            for a, z in zip(flat(n).tolist(), (w * v).tolist()): acc[g - a] += z * x
            err += m[c] * abs(F(s, 2)) * (wnorm[p][j] * lost[q] + wlost[p][j] * norm[q])
    y = acc + acc[::-1]          # real part: twice again
    U = 4 * 2**360 * RD
    if j == 3:
        print('mean of <L_4, G K> %.15f' % float(F(int(y[mid]), U)))
        q4 = rho * (F(int(abs(y).sum() - abs(y[mid])), U) + err) + abs(rho * F(int(y[mid]), U) - 1)
    else: q4 = F(int(abs(y).sum()), U) + err
    print('Q', j, hexup(q4), '  = %.2e, of this left out %.1e' % (float(q4), float(err)))
print('RESULT scale chain 1 done')

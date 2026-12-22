"""Remark on four-fold covers: Z(Q_ab) Z(Q)^2 <= Z(Q_a) Z(Q_b) Z(Q_c) is false for 4-regular graphs.
Q = Ih network modulo G = {x t1 + y t2 + z t3 : x + 2y + 2z = 0} (and a long period along the axis); the sheets are labelled by y and z modulo 2.
T = transfer matrix that adds one cell of the cylinder. For an integer vector u > 0, T u >= c u gives (spectral radius) >= c and T u <= c u gives <= c.
u comes from a floating-point iteration; T u and all comparisons with the four-decimal numbers c are done in integers (int64, with an overflow test).
Second case x + 2y + z = 0: there the program must find that the inequality of the growth rates holds.
Test: trace T^M against a direct count of the finite crystal, built from coordinates."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from networks import crystal, quotient, Z
from order_b import basis
TYPES = ('A1', 'B1', 'A2', 'B2'); TIME = {'A1': 0, 'B1': -10, 'A2': 2, 'B2': -4}           # in eighths of a cell
BONDS = (('A1', 'B1', (0, 0, 0)), ('A1', 'B1', (1, 0, 0)), ('A1', 'B1', (0, 1, 0)), ('A1', 'A2', (0, 0, 0)),
         ('A2', 'B2', (0, 0, 0)), ('A2', 'B2', (1, 0, 0)), ('A2', 'B2', (0, 1, 0)), ('B2', 'B1', (0, 0, 1)))

def gates(h, sheets):
    """sheets: list of parities (i,j): the coordinate i*y+j*z mod 2 of a cell. Pending bonds before time 0, gates of one cell, slots after it."""
    lab = lambda d: tuple((i*d[1]+j*d[2]) % 2 for i, j in sheets); G = [()]
    for _ in sheets: G = [g+(e,) for g in G for e in (0, 1)]
    plus = lambda g, e: tuple((a+b) % 2 for a, b in zip(g, e)); hd = lambda d: sum(a*b for a, b in zip(h, d))
    bond = [(k, n, g) for k in range(8) for n in range(-8, 9) for g in G]       # bond k starting in cell n on sheet g
    ends = lambda e: (8*e[1]+TIME[BONDS[e[0]][0]], 8*(e[1]+hd(BONDS[e[0]][2]))+TIME[BONDS[e[0]][1]])
    pend = [e for e in bond if min(ends(e)) < 0 <= max(ends(e))]; slot = {e: i for i, e in enumerate(pend)}; L = []
    for t, ty in sorted((TIME[ty] % 8, ty) for ty in TYPES):
        n = (t-TIME[ty])//8
        for g in G:
            inc = []
            for k, (a, b, d) in enumerate(BONDS):
                if a == ty: inc.append(((k, n, g), 8*(n+hd(d))+TIME[b]))
                if b == ty: inc.append(((k, n-hd(d), plus(g, lab(d))), 8*(n-hd(d))+TIME[a]))
            low = [e for e, x in inc if x < t]; up = [e for e, x in inc if x > t]; assert len(low) == len(up) == 2
            a, b = slot.pop(low[0]), slot.pop(low[1]); slot[up[0]] = a; slot[up[1]] = b; L.append((a, b))
    return len(pend), L, [slot[k, n+1, g] for k, n, g in pend]

class Transfer:
    def __init__(self, h, sheets, half):
        self.n, L, perm = gates(h, sheets); s = np.arange(1 << self.n, dtype=np.int32); ones = sum((s >> i) & 1 for i in range(self.n))
        self.s = s = s[ones == self.n//2] if half else s; self.k = ones[s]; rank = np.zeros(1 << self.n, np.int32); rank[s] = np.arange(len(s))
        self.pairs = []
        for a, b in L:
            i = np.nonzero(((s >> a) & 1 == 1) & ((s >> b) & 1 == 0))[0]; self.pairs.append((i.astype(np.int32), rank[s[i] ^ (1 << a) ^ (1 << b)]))
        self.back = rank[sum(((s >> i) & 1) << p for i, p in enumerate(perm))]; self.sheets = 2**len(sheets)
    def __call__(self, x):
        x = x.copy(); exact = x.dtype == np.int64
        for i, j in self.pairs:
            if exact: assert int(x.max()) < 2**62       # overflow test: a gate at most doubles the largest entry
            z = x[i]+x[j]; x[i] = z; x[j] = z
        return x[self.back]
    def rate(self, upper, steps):
        x = np.ones(len(self.s))
        for _ in range(steps):
            x = self(x)
            for k in set(self.k.tolist()): m = self.k == k; x[m] /= x[m].max()       # each number of up arrows on its own scale
        u = np.floor(x*2**32).astype(np.int64)+1; v = self(u); r = v/u
        c = int(np.ceil(r.max()*1e4)) if upper else int(np.floor(r.min()*1e4)); assert int(v.max())*10**4 < 2**62 and c*int(u.max()) < 2**62
        assert np.all(10**4*v <= c*u) if upper else np.all(10**4*v >= c*u); return F(c, 10**4)

def compare(h):
    base = Transfer(h, [], True).rate(False, 80); two = [Transfer(h, [p], False).rate(True, 200) for p in ((1, 0), (0, 1), (1, 1))]
    T = Transfer(h, [(1, 0), (0, 1)], True); n = T.n; four = T.rate(False, 50); up4 = T.rate(True, 50)
    print(f'x + {h[1]}y + {h[2]}z = 0: pending bonds {n//4}, {n//2}, {n//2}, {n//2}, {n}; spectral radii')
    print(f'  base >= {float(base):.4f}; two-fold (y) <= {float(two[0]):.4f}, (z) <= {float(two[1]):.4f}, (y+z) <= {float(two[2]):.4f}; four-fold >= {float(four):.4f}')
    left, right = four*base**2, two[0]*two[1]*two[2]; print(f'  four-fold * base^2 >= {float(left):.2f}, product of the two-fold ones <= {float(right):.2f}')
    if left > right: return 'violated'
    b2 = Transfer(h, [], True).rate(True, 80); lows = [Transfer(h, [p], True).rate(False, 200) for p in ((1, 0), (0, 1), (1, 1))]
    return 'holds' if up4*b2**2 < lows[0]*lows[1]*lows[2] else 'undecided'

def traces():
    nb, B = basis('H'); ok = True; h = (1, 2, 2); M = 4
    for name, sh, rows in (('base', [], [(-2, 1, 0), (-2, 0, 1)]), ('y', [(1, 0)], [(-4, 2, 0), (-2, 0, 1)]), ('z', [(0, 1)], [(-2, 1, 0), (-4, 0, 2)]), ('y+z', [(1, 1)], [(0, 1, -1), (-4, 1, 1)])):
        T = Transfer(h, sh, False); A = np.array([T(e) for e in np.eye(len(T.s))]); P2 = A@A; tr = round(float((P2*P2.T).sum()))
        V, E = quotient(nb, [tuple(sum(x[i]*B[i][k] for i in range(3)) for k in range(3)) for x in rows+[(M, 0, 0)]]); d = Z(V, E); ok &= d == tr
        print(f'  {name}: trace T^{M} = {tr}, direct count on {V} oxygens = {d}')
    return ok

ok = traces(); a = compare((1, 2, 2)); b = compare((1, 2, 1)); print(f'inequality of the growth rates: {a} for x+2y+2z = 0, {b} for x+2y+z = 0')
good = ok and a == 'violated' and b == 'holds'; print('RESULT four-fold covers: counterexample confirmed' if good else 'FAILED'); sys.exit(not good)

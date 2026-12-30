"""Test of the letters of vertical contour edges (Section 6, Remark 6.3) against the definition of the sign eta; no rule is put in.
    contour_test.py                 the rule of the paper: must agree in every case
    contour_test.py column          CONTROL: letter = parity of the column only; this must FAIL
Second part: the sum over all clusters of the window, weights read off from the classes, must not exceed half the contour sum S."""
import sys, os, numpy as np
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
from check_float import contour_sum
W = 4; STEP = ((1, 0), (0, 1), (-1, 0), (0, -1))                       # right, up, left, down
rule_paper = lambda x, d: (x-1) % 2 if d == 1 else x % 2               # 0 = letter s, 1 = letter w ; column x separates the bonds x-1 and x
rule_column = lambda x, d: (x-1) % 2

def flood(start, allowed):
    st = [start]; seen = {start}
    while st:
        j, k = st.pop()
        for q in ((j+1, k), (j-1, k), (j, k+1), (j, k-1)):
            if q in allowed and q not in seen: seen.add(q); st.append(q)
    return seen

def clusters():
    cells = [(j, k) for j in range(W) for k in range(W)]; frame = {(j, k) for j in range(-1, W+1) for k in range(-1, W+1)}
    for mask in range(1, 1 << (W*W)):
        C = frozenset(cells[i] for i in range(W*W) if mask >> i & 1)
        if min(j for j, k in C) or min(k for j, k in C): continue      # one representative of every translation class
        if len(flood(next(iter(C)), C)) == len(C) and flood((-1, -1), frame-C) == frame-C: yield C

def trace(C):
    """closed curve with C on its left: list of (point, direction of the step that leaves it)"""
    k0 = min(k for j, k in C); x, y, d = min(j for j, k in C if k == k0), k0, 0; start = (x, y, d); out = []
    sides = lambda x, y, d: {0: ((x, y), (x, y-1)), 1: ((x-1, y), (x, y)), 2: ((x-1, y-1), (x-1, y)), 3: ((x, y-1), (x-1, y-1))}[d]
    while True:
        out.append((x, y, d)); x += STEP[d][0]; y += STEP[d][1]
        for turn in (1, 0, 3):
            l, r = sides(x, y, (d+turn) % 4)
            if l in C and r not in C: d = (d+turn) % 4; break
        if (x, y, d) == start: return out

def from_classes(C, walk, sigma):
    """numbers of payments (V_s, V_w, h_0, C_s, C_w); eta = sigma on C and -sigma around it; class strong if eta*(-1)^j = +1"""
    cls = lambda q: 0 if (sigma if q in C else -sigma)*(-1)**q[0] == 1 else 1; n = len(walk); c = [0]*5
    for i in range(n):
        d = walk[i][2]; x, y, e = walk[(i+1) % n]; low = cls((x-1, y-1)), cls((x, y-1)); high = cls((x-1, y)), cls((x, y))
        if d % 2 and e % 2: assert low[0] == low[1] == high[0] == high[1]; c[low[0]] += 1
        elif d % 2 == 0 and e % 2 == 0: assert low[0] != low[1] and high[0] != high[1] and low[0] != high[0]; c[2] += 1
        else:
            row = low if (d == 1 or e == 3) else high; assert row[0] == row[1]; c[3+row[0]] += 1
    return tuple(c)

def from_rule(walk, shift, rule):
    n = len(walk); c = [0]*5
    for i in range(n):
        d = walk[i][2]; x, y, e = walk[(i+1) % n]; t = rule(x+shift, d if d % 2 else e)
        if d % 2 and e % 2: c[t] += 1
        elif d % 2 == 0 and e % 2 == 0: c[2] += 1
        else: c[3+t] += 1
    return tuple(c)

if __name__ == '__main__':
    guard(100); control = 'column' in sys.argv[1:]; rule = rule_column if control else rule_paper; cases = wrong = n = 0; total = Counter()
    for C in clusters():
        n += 1; w = trace(C)
        for sigma in (1, -1):
            total[from_classes(C, w, sigma)] += len(C)
            for parity in (0, 1):                                      # both positions of the window relative to the parity of the bonds
                Cs = C if parity == 0 else frozenset((j+1, k) for j, k in C); ws = w if parity == 0 else [(x+1, y, d) for x, y, d in w]
                cases += 1; wrong += from_classes(Cs, ws, sigma) != from_rule(ws, 0 if sigma == 1 else 1, rule)
    print('clusters without holes in a 4 x 4 window: %d ; cases %d ; rule "%s" wrong in %d' % (n, cases, 'column' if control else 'paper', wrong))
    K = np.array(list(total)); M = np.array(list(total.values()), float); rng = np.random.default_rng(1); above = used = 0; big = 0.
    for t in range(60):
        q = rng.uniform(.02, .5, 5)*(1 if t % 2 else .5); s = contour_sum(*q, column_rule=control)
        if s is None: continue
        ratio = (M*np.prod(q[None]**K, 1)).sum()/(s/2); used += 1; above += ratio > 1+1e-9; big = max(big, ratio)
    print('random payments with growth rate < 1: %d ; enumeration above S/2 in %d ; largest ratio %.4f' % (used, above, big))
    ok = wrong == 0 and above == 0; print('RESULT', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

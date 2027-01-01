"""Theorem 4: lower bound of the binding b = 2 e1 - e2 of two holes, for every J/t >= 3/5.
Grid: exact bounds of one_hole.py and two_holes.py.  Between two grid points e1 is concave in J, so it lies above its chord,
and the energy of a fixed trial state is a straight line in J, so the bound holds on the whole interval if it holds at both ends.
From J/t = 4 on: the bound by hand of the paper."""
import os, sys, resource, platform; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import isqrt
import one_hole as O, two_holes as P
def main(size=450):
    G = [(F(3, 5), F(4, 5)), (F(7, 10), F(4, 5)), (F(4, 5), F(4, 5)), (F(1), F(39, 50)), (F(5, 4), F(39, 50)), (F(3, 2), F(39, 50)), (F(2), F(39, 50)), (F(5, 2), F(39, 50)), (F(3), F(39, 50)), (F(7, 2), F(39, 50)), (F(4), F(39, 50))]
    T = O.table(8); e1 = {J: -O.up(O.bound(T, J, 8, q)[0]) for J, q in G}; B = P.build(size, 6); M = B.mats(); line = {J: B.exact(J, M) for J, _ in G}
    print('one hole:', len(T), 'classes; two holes:', len(B.reps), 'states up to symmetry, every even side >=', 2*((2*B.E+2)//2)); ok = True
    for J, _ in G:
        x, y = line[J]; e2 = O.up(x+y*J); print(f'J/t = {float(J):.2f}   e1 >= {float(e1[J]):.6f}   e2 <= {float(e2):.6f}   binding >= {float(2*e1[J]-e2):.4f} t'); ok &= 2*e1[J]-e2 > 0
    low = []
    for (a, _), (b, _) in zip(G, G[1:]): low.append(max(min(2*e1[J]-line[c][0]-line[c][1]*J for J in (a, b)) for c in (a, b)))
    print('between the grid points, binding >=', ', '.join('%.3f' % (int(x*1000)/1000) for x in low)); ok &= min(low) > 0
    J, q = F(4), F(4, 5)       # by hand: e1 >= J - 4 q t; conditions for 1 and for 2 or more broken rungs, then b >= J/2 + sqrt(J^2/4 + 16) - 8 q, growing with J
    hand = 1/q-q <= J*(1-1/(2*q)) and 1/q+3-4*q <= 2*J*(1-1/(2*q*q)); r = F(isqrt(int((J*J/4+16)*10**12)), 10**6); print('J/t >= 4 by hand:', 'conditions hold,' if hand else 'CONDITIONS FAIL,', 'binding >= %.4f t' % float(J/2+r-8*q)); ok &= hand and J/2+r-8*q > 0
    ctl = all(2*(e1[J]-F(1, 20))-line[J][0]-line[J][1]*J > 0 for J, _ in G); print('control, bound of one hole lowered by t/20:', 'ACCEPTED, THE TEST IS BLIND' if ctl else 'refused, as it must be')
    blind = [c for c in (((0,)*9, ()), ((0, 1, 0), ((0, 1),))) if O.complete({k: v for k, v in T.items() if k != c}, 8)]; print('control, one class left out of the list:', 'ACCEPTED, THE TEST IS BLIND' if blind else 'refused, as it must be')
    return ok and not ctl and not blind
if __name__ == '__main__':
    ok = main(); m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if platform.system() == 'Darwin' else 2**10); print('peak memory %.0f MB' % m); print('BINDING FOR EVERY J/t >= 0.6:', 'CONFIRMED' if ok else 'NOT CONFIRMED'); sys.exit(not ok)

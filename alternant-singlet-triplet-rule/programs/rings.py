# Rings of n atoms (and the octagon frame): V has the value r on the alternating charge pattern and 1 on all other neutral patterns. Largest r with S1 < T1 for some hopping t. Also: extended Hubbard ring, U = 1, neighbours V1 = (1-r)/2, that is r = (U - 2 V1)/U.
import numpy as np
from ed import *
def pair(n, W, t):
    T = np.zeros((n, n))
    for i in range(n): T[i, (i+1) % n] = T[(i+1) % n, i] = -t
    h = n//2; s = lowest(T, W, h, h, 2, True, 1e-9); return s[1] - lowest(T, W, h+1, h-1, 1, False, 1e-9)[0]
def worst(n, W, grid):
    g = [(pair(n, W, t), t) for t in grid]; i = int(np.argmin([x[0] for x in g])); lo, hi = grid[max(i-1, 0)], grid[min(i+1, len(grid)-1)]
    for _ in range(5 if n < 10 else 2):
        a, b = lo+(hi-lo)/3, hi-(hi-lo)/3; x, y = pair(n, W, a), pair(n, W, b); g += [(x, a), (y, b)]; lo, hi = (lo, b) if x < y else (a, hi)
    return min(g)
for n in (4, 6, 8, 10):
    s = (-1.)**np.arange(n); J = np.outer(s, s)/n; grid = np.exp(np.linspace(np.log(.06), np.log(2.5), 12 if n < 10 else 7))
    for name, V, hi in (('alternating pattern only', lambda r: np.eye(n)-(1-r)*J, .5), ('neighbours only, V1 = (1-r)/2', lambda r: np.eye(n)+(1-r)*.5*np.array([[1.*((i-j) % n in (1, n-1)) for i in range(n)] for j in range(n)]), .5)):
        m0, t0 = worst(n, V(0. if 'alt' in name else 1e-6), grid)
        if m0 > -1e-7: print('ring %2d, %-30s no inversion even at r = 0: smallest S1 - T1 = %.4f at t = %.3f' % (n, name, m0, t0), flush=True); continue
        lo = 0.
        for _ in range(10 if n < 10 else 6):
            m = (lo+hi)/2; lo, hi = (m, hi) if worst(n, V(m), grid)[0] < -1e-8 else (lo, m)
        print('ring %2d, %-30s at r = 0: S1 - T1 = %.4f at t = %.3f; inversion possible up to r = %.4f (t = %.3f)' % (n, name, m0, t0, lo, worst(n, V(lo), grid)[1]), flush=True)
print(peak()); print('RINGS DONE')

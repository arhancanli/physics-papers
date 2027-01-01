"""Upper bound for the energy e2 of two holes, one in each layer, square lattice.  Trial state of total momentum 0 made of pairing
states with integer weights; energy = exact quotient of integers.  States are kept relative to the hole of layer 1."""
import os, sys, resource, platform; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from collections import defaultdict
from fractions import Fraction as F
from rules import *
E4 = ((1, 0), (-1, 0), (0, 1), (0, -1)); S = 30
OPS = [lambda a, m=m: (m[0]*a[0]+m[1]*a[1], m[2]*a[0]+m[3]*a[1]) for m in ((1,0,0,1), (0,-1,1,0), (-1,0,0,-1), (0,1,-1,0), (1,0,0,-1), (-1,0,0,1), (0,1,1,0), (0,-1,-1,0))]
def canon(s):
    (x, y), Y, p = s; f = lambda a: (a[0]-x, a[1]-y)
    return f(Y), tuple(sorted((f(a), f(b)) for a, b in p.items()))
full = lambda c: ((0, 0), c[0], dict(c[1]))
def orbit(c):
    o = set()
    for s in (full(c), (c[0], (0, 0), {b: a for a, b in c[1]})):
        for g in OPS: o.add(canon((g(s[0]), g(s[1]), {g(a): g(b) for a, b in s[2].items()})))
    return o
def extent(c): return max([0]+[abs(z) for a in (c[0],)+tuple(a for q in c[1] for a in q) for z in a])
def images(c):
    s = full(c); X, Y, p = s
    return [canon(hop1(s, (X[0]+e[0], X[1]+e[1]))) for e in E4]+[canon(hop2(s, (Y[0]+e[0], Y[1]+e[1]))) for e in E4], [canon(repair(s, x, 2)) for x in repairable(s, 2)], cost(s)
def overlap(inv, pk):                # 2^S times 2^(closed loops - pairs); inv = inverse of the left pairing
    left = set(inv.values()) | set(pk); n = len(left); k = 0
    while left:
        a = b = left.pop(); k += 1
        while True:
            c = pk.get(b, b); b = inv.get(c, c)
            if b == a: break
            left.discard(b)
    return 1 << (S-n+k)
class Basis:
    def __init__(s, ext): s.ext = ext; s.reps = []; s.raw = {}; s.im = []; s.M = {}; s.E = 0
    def add(s, c):
        o = orbit(c)
        if c in s.raw or extent(c) > s.ext: return
        j = len(s.reps); s.reps.append((c, len(o), {b: a for a, b in c[1]}))
        hop, rep, one = defaultdict(int), defaultdict(int), defaultdict(int); cst = images(c)[2]
        for r in o:
            s.raw[r] = j; h, q, _ = images(r); one[r] += 1
            for k in h: hop[k] += 1
            for k in q: rep[k] += 1
        keys = set(hop) | set(rep) | set(one); s.E = max(s.E, max(map(extent, keys))); by = defaultdict(list)
        for k in keys: by[k[0]].append((dict(k[1]), hop.get(k, 0), rep.get(k, 0), one.get(k, 0)))
        s.im.append((by, cst, hop, rep))
        for i, (ci, ni, inv) in enumerate(s.reps):
            for a, b in ((i, j), (j, i)):
                if (a, b) in s.M: continue
                ca, na, inv = s.reps[a]; by, cst = s.im[b][:2]; h = r = g = 0
                for pk, x, y, z in by.get(ca[0], ()):
                    o2 = overlap(inv, pk); h += x*o2; r += y*o2; g += z*o2
                s.M[a, b] = (na*h, na*r, na*g, cst*na*g)
    def mats(s):
        n = len(s.reps); return [np.array([[float(s.M[i, j][k]) for j in range(n)] for i in range(n)])/2.**S for k in range(4)]
    def solve(s, J, mats=None):
        h, r, g, c = mats or s.mats(); A = -h-J/2*r+J*c; A = (A+A.T)/2; d = np.sqrt(np.diag(g)); e, v = np.linalg.eigh(g/np.outer(d, d)); k = e > 1e-7; P = v[:, k]/np.sqrt(e[k])/d[:, None]
        e, v = np.linalg.eigh(P.T@A@P); return e[0], P@v[:, 0]
    def grow(s, J, m):
        _, c = s.solve(J); score = defaultdict(float)
        for j, (by, cst, hop, rep) in enumerate(s.im):
            for k, x in hop.items(): score[k] += c[j]*x
            for k, x in rep.items(): score[k] += c[j]*x*J/2
        best = sorted((k for k in score if k not in s.raw and extent(k) <= s.ext), key=lambda k: -abs(score[k])); done = 0
        for k in best:
            if k not in s.raw: s.add(k); done += 1
            if done == m: break
    def exact(s, J, mats):           # returns a, b with e2(J') <= a + b J' for every J' (units t), exact
        _, c = s.solve(float(J), mats); c = [int(x) for x in np.rint(c/np.abs(c).max()*10**6)]; z = [0]*4; n = len(c)
        for i in range(n):
            if c[i]:
                for j in range(n):
                    if c[j]:
                        m = s.M[i, j]; f = c[i]*c[j]
                        for k in range(4): z[k] += f*m[k]
        assert z[2] > 0
        return F(-z[0], z[2]), F(2*z[3]-z[1], 2*z[2])
def build(size, ext, Js=(.6, 1.5)):
    B = Basis(ext); B.add(((0, 0), ())); k = 0
    while len(B.reps) < size: n = len(B.reps); B.grow(Js[k % len(Js)], min(size-n, max(4, n//2))); k += 1
    return B
if __name__ == '__main__':
    B = build(int(sys.argv[1]), int(sys.argv[2])); M = B.mats(); print(len(B.reps), 'states up to symmetry,', len(B.raw), 'in all; largest distance', B.E, 'so every even side >=', 2*((2*B.E+2)//2))
    for a in sys.argv[3:]:
        x, y = B.exact(F(a), M); e = x+y*F(a); print(f'J/t = {a}: e2 <= {float(e):.6f} t', flush=True)
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if platform.system() == 'Darwin' else 2**10); print('peak memory %.0f MB' % m)

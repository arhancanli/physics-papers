"""Lower bound for the energy e1 of one hole, every bipartite layer in which a site has at most 4 neighbours.  Exact fractions.
class of a state = word of sublattices along the open chain (free spin ... hole) and cyclic words of the closed chains.
For ANY positive function w of the class:  -e1 <= max over classes of (rates w(after))/w(before) - cost.  Tail: w = kap q^n."""
import os, sys, resource, platform; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import product
from math import gcd
from rules import *
def classes_of(s, sub):              # class of a state with labelled sites
    X, Y, p = s; f = sub[X]; w = [sub[Y] ^ f]; c = Y; seen = {Y}
    while c != X: c = p[c]; seen.add(c); w.append(sub[c] ^ f)
    cyc = []
    for a in p:
        if a in seen: continue
        z = []; c = a
        while c not in seen: seen.add(c); z.append(sub[c] ^ f); c = p[c]
        cyc.append(min(tuple(z[i:]+z[:i]) for i in range(len(z))))
    return tuple(w), tuple(sorted(cyc))
def state(cl):                       # one labelled state of a class; site 0 is the free spin
    sub = {}; p = {}; k = 0
    for j, word in enumerate((cl[0],)+cl[1]):
        ids = list(range(k, k+len(word))); k += len(word); sub.update(zip(ids, word))
        for a, b in zip(ids, ids[1:]): p[a] = b
        if j: p[ids[-1]] = ids[0]
        else: X = ids[-1]
    return (X, 0, p), sub
def moves(cl):                       # classes after: the hole enters a broken rung (list), a straight rung; after repairs (list)
    s, sub = state(cl); X = s[0]; new = len(sub); inside = [classes_of(hop1(s, y), sub) for y in sub if sub[y] != sub[X]]
    sub2 = dict(sub); sub2[new] = 1-sub[X]
    return inside, classes_of(hop1(s, new), sub2), [classes_of(repair(s, x, 1), sub) for x in repairable(s, 1)]
size = lambda cl: len(cl[0])+sum(map(len, cl[1]))-1      # broken rungs without that of the hole
def every(N):                       # every class with at most N broken rungs besides that of the hole: all words, all families of closed chains
    L = [z for k in range(2, N+1) for z in product((0, 1), repeat=k) if z == min(z[i:]+z[:i] for i in range(k))]
    def loops(n, i):
        yield ()
        for j in range(i, len(L)):
            if len(L[j]) > n: break
            for r in loops(n-len(L[j]), j): yield (L[j],)+r
    return [(w+(0,), tuple(sorted(z))) for z in loops(N, 0) for m in range(N-sum(map(len, z))+1) for w in product((0, 1), repeat=m)]
def table(N): return {c: moves(c) for c in every(N)}
def complete(T, N):                  # two tests: no move inside the window leaves the table; numbers of classes as in the generating function
    count = [2**k for k in range(N+1)]                   # open chains; a closed chain of k rungs: sum_i 2^gcd(i, k) / k words (Burnside)
    for k in range(2, N+1):
        for _ in range(sum(2**gcd(i, k) for i in range(k))//k):
            for j in range(k, N+1): count[j] += count[j-k]
    return all(d in T for c in T for d in T[c][0]+T[c][2]+[T[c][1]] if size(d) <= N) and [sum(size(c) == k for c in T) for k in range(N+1)] == count
def kappa(T, w, N, q): return max(w[c]/q**size(c) for c in T if size(c) >= N-1)
def value(T, w, c, J, N, tail, t=1):
    ins, ext, rep = T[c]; e = w[ext] if ext in w else tail; v = sorted([w[d] for d in ins]+[e]*4, reverse=True)[:4]
    return t*sum(v)+J/2*sum(w[d] for d in rep)
def bound(T, J, N, q, rounds=260):   # J, q fractions; returns an exact upper bound of -e1
    if not complete(T, N): raise ValueError('the list of classes is not complete')
    Jf, qf = float(J), float(q); w = {c: qf**size(c) for c in T}; sh = Jf*(N+1)+1
    for _ in range(rounds):
        tail = kappa(T, w, N, qf)*qf**(N+1); u = {c: value(T, w, c, Jf, N, tail)+(sh-Jf*(1+size(c)))*w[c] for c in T}; m = max(u.values()); w = {c: x/m for c, x in u.items()}
    W = {c: F(max(1, round(x*10**12)), 10**12) for c, x in w.items()}
    tail = kappa(T, W, N, q)*q**(N+1); lam = max(value(T, W, c, J, N, tail)/W[c]-J*(1+size(c)) for c in T)
    assert 2*q*q > 1 and q <= 1                       # then the tail bound falls with n
    n = N+1; far = 1/q+3+J*n/(2*q*q)-J*(1+n)
    return max(lam, far), lam, far, W
def up(x, d=6): k = 10**d; return F(-((-x.numerator*k)//x.denominator), k)
if __name__ == '__main__':
    N = int(sys.argv[1]); T = table(N); print('window: up to', N, 'broken rungs,', len(T), 'classes', flush=True)
    for a in sys.argv[2:]:
        J, q = (F(x) for x in a.split(':')); b, lam, far, W = bound(T, J, N, q); print(f'J/t = {float(J)}: e1 >= {float(-up(b)):.6f} t   (window {float(-lam):.7f}, tail {float(-far):.4f}, q = {q})', flush=True)
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if platform.system() == 'Darwin' else 2**10); print('peak memory %.0f MB' % m)

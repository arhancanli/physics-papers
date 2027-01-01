"""Floating point, clusters of 6 rungs, no exchange inside a layer: the hopping tp between the layers at which two holes stop
binding, and the repulsion V n1 n2 that does the same.  Outside the theorems.  usage: limits.py ring|layer J [V]"""
import os, sys, itertools, numpy as np
def sector(n, B, holes):             # matrices on n rungs with 2n - holes electrons, lowest |S^z|; sites 0..n-1 layer 1, n..2n-1 layer 2
    up = (2*n-holes)//2; S = [c for h in itertools.combinations(range(2*n), holes) for u in itertools.combinations([i for i in range(2*n) if i not in h], up) for c in [tuple(0 if i in h else 1 if i in u else 2 for i in range(2*n))]]
    ix = {c: k for k, c in enumerate(S)}; R = [(i, n+i) for i in range(n)]; out = []
    def hops(bonds):
        I, K, X = [], [], []
        for k, c in enumerate(S):
            for a, b in bonds:
                for i, j in ((a, b), (b, a)):
                    if c[i] == 0 and c[j]:
                        d = list(c); d[i], d[j] = c[j], 0; lo, hi = sorted((i, j)); I.append(ix[tuple(d)]); K.append(k); X.append(-(-1.)**sum(1 for m in range(lo+1, hi) if c[m]))
        return np.array(I, int), np.array(K, int), np.array(X)
    I, K, X = [], [], []
    for k, c in enumerate(S):
        for a, b in R:
            if c[a] and c[b] and c[a] != c[b]: d = list(c); d[a], d[b] = c[b], c[a]; I += [k, ix[tuple(d)]]; K += [k, k]; X += [-.5, .5*(1)]
    nn = np.array([sum(1. for a, b in R if c[a] and c[b]) for c in S])
    return len(S), hops([(a+o, b+o) for a, b in B for o in (0, n)]), hops(R), (np.array(I, int), np.array(K, int), np.array(X)), nn
def energy(sec, J, tp, V, steps=130):
    D, A, R, X, nn = sec; f = lambda m, v: np.bincount(m[0], m[2]*v[m[1]], minlength=D)
    v = np.random.default_rng(1).normal(size=D); v /= np.linalg.norm(v); u = 0*v; b = 0; al, be = [], []
    for _ in range(steps):
        w = f(A, v)+tp*f(R, v)+J*f(X, v)+V*nn*v-b*u; a = w@v; w -= a*v; al.append(a); b = np.linalg.norm(w)
        if b < 1e-9: break
        u, v = v, w/b; be.append(b)
    k = len(al); return np.linalg.eigvalsh(np.diag(al)+np.diag(be[:k-1], 1)+np.diag(be[:k-1], -1))[0]
if __name__ == '__main__':
    n = 6; B = [(i, (i+1) % 6) for i in range(6)] if sys.argv[1] == 'ring' else [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]; J = float(sys.argv[2]); S = [sector(n, B, h) for h in (0, 1, 2)]
    b = lambda tp, V: (lambda e: 2*e[1]-e[0]-e[2])([energy(s, J, tp, V) for s in S])
    def zero(f, hi):
        lo = 0.
        while f(hi) > 0: hi *= 2
        for _ in range(9): m = (lo+hi)/2; lo, hi = (m, hi) if f(m) > 0 else (lo, m)
        return (lo+hi)/2
    print(sys.argv[1], 'J/t =', J, ': binding %.3f t; zero at tp/t = %.2f' % (b(0, 0), zero(lambda x: b(x, 0), 2.)), '; zero at V/J = %.1f' % (zero(lambda x: b(0, x), 8*J)/J) if len(sys.argv) > 3 else '')

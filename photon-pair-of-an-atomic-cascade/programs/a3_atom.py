"""Test of the ORDER g = alpha^(3/2) of the theorem on the cascade: toy atom with 5 states and couplings of all kinds (counter-rotating, inside a level, square term),
M field modes, at most 3 photons.  usage: a3_atom.py M g1 g2 ...   For every g once with a degenerate pair of levels and once with the pair split by g^(4/3) (= alpha^2)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import math, numpy as np
M = int(sys.argv[1]); W = 1.6; dw = W/M; w = (np.arange(M)+.5)*dw; n = 5; lev = np.array([0, 1, 1, 2, 3]); E0 = 1.0
rng = np.random.default_rng(7); X = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)); X = (X+X.conj().T)/2
for i, j, v in ((3, 1, 1.1), (3, 2, .5j), (0, 1, .8), (0, 2, .3), (0, 3, .35)): X[i, j] = v; X[j, i] = np.conj(v)
hf = lambda x: x**1.5*np.exp(-(x/.9)**4); h = hf(w)*math.sqrt(dw); Q = .3*X@X; xf = (np.arange(40000)+.5)*8e-5
def pv(e):                                                # integral of h^2/(x-e-i0)
    if e <= 0: return complex(np.sum(hf(xf)**2/(xf-e))*8e-5)
    c = hf(e)**2; return complex(np.sum((hf(xf)**2-c)/(xf-e))*8e-5+c*math.log((3.2-e)/e), math.pi*c)
low = np.where(lev[:, None] < lev[None, :], X, 0)
def setup(spl):                                           # energies, matrix b of shifts and widths, dressing T, two-photon part r
    E = np.array([0, .6-spl/2, .6+spl/2, 1.0, 1.7]); b = np.zeros((n, n), complex); T = np.zeros((M, n, n), complex)
    for c in range(n):
        v = (Q-X@np.diag([pv(E[c]-E[s]) for s in range(n)])@X)[:, c]; b[:, c] = np.where(lev == lev[c], v, 0)
        for s in range(n):
            if lev[s] > lev[c]: T[:, s, c] = -h*X[s, c]/(E[s]+w-E[c])
            if lev[s] == lev[c]: T[:, s, c] = np.where(w >= 2*spl, -h*X[s, c]/(E[s]+w-E[c]), 0)
    S = np.einsum('j,ab,kbc->jkac', h, X, T)-np.einsum('jab,bc,k->jkac', T, low, h); S = (S+S.transpose(1, 0, 2, 3))/2
    return E, b, T, np.where(lev[:, None] < lev[None, :], S, 0)
W2 = w[:, None]+w; sh = [0, w, W2, W2[:, :, None]+w]
sym = lambda x, m: x if m == 0 else (x+x.transpose(0, 2, 1))/math.sqrt(2) if m == 1 else (x+x.transpose(0, 1, 3, 2)+x.transpose(0, 3, 2, 1))/math.sqrt(3)
cre = lambda A, v, m: sym(np.multiply.outer(np.tensordot(A, v, axes=(1, 0)), h), m)
ann = lambda A, v, m: math.sqrt(m)*np.tensordot(np.tensordot(A, v, axes=(1, 0)), h, axes=(m, 0))
def H(v, g, E, B, C, two=None):                          # C: creation part; for the full operator also annihilation
    o = []
    for m in range(4):
        y = ((E-E0).reshape((n,)+(1,)*m)+sh[m])*v[m]+g*g*np.tensordot(B, v[m], axes=(1, 0))
        if m: y = y+g*cre(C, v[m-1], m-1)
        if two is None and m < 3: y = y+g*ann(C, v[m+1], m+1)
        if two is not None and m == 2: y = y+g*g*math.sqrt(2)*np.einsum('jkab,b->ajk', two, v[0])
        if two is not None and m == 3: z = np.einsum('jkab,bl->ajkl', two, v[1]); y = y+g*g*math.sqrt(6)/3*(z+z.transpose(0, 1, 3, 2)+z.transpose(0, 3, 2, 1))
        o.append(y)
    return o
def dress(v, g, T): return [v[0]]+[v[m+1]+g*sym(np.moveaxis(np.einsum('kab,b...->ka...', T, v[m]), 0, -1), m) for m in range(3)]
def start(): v = [np.zeros((n,)+(M,)*m, complex) for m in range(4)]; v[0][3] = 1; return v
def evolve(f, v, t):
    N = int(t/.2)+1; d = t/N; ax = lambda c, k: [x+c*y for x, y in zip(v, k)]
    for _ in range(N):
        a = f(v); b = f(ax(-.5j*d, a)); c = f(ax(-.5j*d, b)); e = f(ax(-1j*d, c)); v = [x-1j*d/6*(p+2*q+2*r+s) for x, p, q, r, s in zip(v, a, b, c, e)]
    return v
dist = lambda a, b: math.sqrt(sum(float(np.linalg.norm(x-y))**2 for x, y in zip(a, b)))
print('modes %d recurrence time %.0f' % (M, 2*math.pi/dw), flush=True)
for g in map(float, sys.argv[2:]):
    t = .64/g**2
    for spl in (0., g**(4/3)):
        E, b, T, r = setup(spl); psi = evolve(lambda v: H(v, g, E, Q, X), start(), t); phi = evolve(lambda v: H(v, g, E, b, low, r), start(), t)
        ps2 = evolve(lambda v: H(v, g, E, Q, X), dress(start(), g, T), t)
        if spl: Ew, bw, Tw, rw = setup(0.); wrong = evolve(lambda v: H(v, g, Ew, bw, low, rw), start(), t)      # splitting left out
        else: wrong = evolve(lambda v: H(v, g, E, np.where(np.eye(n) > 0, 1j*b.imag, 0), low, r), start(), t)     # level shifts left out
        print('%s g=%.4f time=%.0f splitting/width=%.1f error=%.3f dressed=%.3f control=%.3f memory=%.0f' % ('split' if spl else 'degenerate', g, t, spl/(-2*b[1, 1].imag*g*g), dist(psi, phi)/g, dist(ps2, dress(phi, g, T))/g, dist(psi, wrong)/g, check(290)), flush=True)
print('RESULT a3 done')

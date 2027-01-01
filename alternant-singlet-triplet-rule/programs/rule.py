# Random tests of Theorem 1, Theorem 2 and the corollaries (Hubbard form), with controls that must fail.
import numpy as np
from ed import *
rng = np.random.default_rng(7); Z = np.zeros
def real(V, p=1.):
    A = np.triu(rng.normal(size=(V, V)) * (rng.random((V, V)) < p)); return A + np.triu(A, 1).T
def bip(a, b, p=1.):
    T = Z((a+b, a+b)); T[:a, a:] = rng.normal(size=(a, b)) * (rng.random((a, b)) < p); return T + T.T
def line(name, n, bad, m): print('%-62s cases %4d  violations %3d  smallest margin %.2e' % (name, n, bad, m))
m, n, bad = 9, 0, 0                               # Theorem 1: attraction, every graph, every M; -U n n = -U/2 q^2 + U/2 n + const
for c in range(120):
    V = 4 if c % 3 else 5; A = real(V, rng.choice([.4, 1.])); U = rng.exponential(size=V) * rng.choice([.3, 3]) * (rng.random(V) < .9); off = A - np.diag(np.diag(A)); e = np.diag(A) - U/2
    L = [dense(off, -np.diag(U), e, M, M)[:2] + .5*U.sum() for M in range(V+1)]
    for M in range(1, V): g = 2*L[M][1] - L[M+1][0] - L[M-1][0]; n += 1; bad += g < -1e-9; m = min(m, g)
line('Theorem 1, attraction, 4 and 5 sites, all M', n, bad, m); tot = bad
def rep(T, U, e, extra=0):
    V = len(T); k = {}; lo = (V + extra) // 2
    for d in range(0, 3): k[d] = dense(T, np.diag(U), e, V+extra-lo+d, lo-d)
    return k                                      # k[0]: lowest |S_z|, k[1]: one more
for name, mk, lv, ex in (('Theorem 2, 2+2 atoms, S1 - T1', lambda: bip(2, 2, .8), 0, 0), ('Theorem 2, 1+3 atoms (triplet ground state), S_z = 1', lambda: bip(1, 3), 1, 0), ('radicals, 2+3 atoms: D1 - D0 >= (Q1 - D0)/2', lambda: bip(2, 3), 0, 0),
  ('graph in two separate pieces, S1 - T1', lambda: np.kron(np.eye(2), bip(1, 1)), 0, 0), ('CONTROL hopping inside one half', lambda: bip(2, 2) + np.pad(np.array([[0, 1.], [1, 0]]) * rng.normal(), (0, 2)), 0, 0), ('CONTROL unequal site energies', lambda: bip(2, 2), 0, 0), ('CONTROL two electrons more', lambda: bip(2, 2), 0, 2)):
    m, n, bad = 9, 0, 0
    for c in range(200 if '2+3' not in name else 60):
        T = mk(); V = len(T); U = rng.exponential(size=V) * rng.choice([.5, 5]); e = rng.normal(size=V) * 2 if 'energies' in name else Z(V); k = rep(T, U, e, ex)
        left = k[lv-1][0] if lv else (k[1][0] if V % 2 == 0 else k[0][0]); g = k[lv][1] - .5*(k[lv+1][0] + left); n += 1; bad += g < -1e-9; m = min(m, g)
    line(name, n, bad, m); tot += 0 if 'CONTROL' in name else bad
T = Z((5, 5))
for i in range(5): T[i, (i+1) % 5] = T[(i+1) % 5, i] = -1.
P = Z((8, 8))
for i, j in [(i, (i+1) % 8) for i in range(8)] + [(0, 4)]: P[i, j] = P[j, i] = -2.4
for U in (5., 11.13):
    s = lowest(P, U*np.eye(8), 4, 4, 2, True); t = lowest(P, U*np.eye(8), 5, 3, 1); print('CONTROL pentalene frame, hopping 2.4, U = %.2f: S1 - T1 = %.3f (must be negative)' % (U, s[1]-t[0])); tot += s[1] > t[0]
print(peak()); print('RULE OK' if tot == 0 else 'RULE FAILED')

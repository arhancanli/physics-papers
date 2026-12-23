# Cluster simulation (illustration, not part of the proof).  usage: montecarlo.py mode L K sweeps [picture]
# mode rule: neighbours differ, coupling K; mode free: coupling K alone.  Two-colour cluster moves: choose two colours, swap them on random clusters.
import numpy as np, sys
from math import exp, sqrt
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
mode, L, K, sweeps = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rng = np.random.default_rng(int(1000*L+10000*K)); N = L**3
x = np.indices((L,)*3).reshape(3, -1); at = lambda v: np.ravel_multi_index(tuple((x+np.array(v)[:, None]) % L), (L,)*3)
nn = [at(v) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]; dd = [at(v) for v in ((1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1))]
V = np.array([[1, 0], [-.5, sqrt(3)/2], [-.5, -sqrt(3)/2]]); s = x.sum(0) % 2 if mode == 'rule' else rng.integers(0, 3, N); sign = 1-2*(x.sum(0) % 2)
eta, st, un = [], [], []
for t in range(sweeps):
    c = rng.integers(0, 3); act = s != c; I, J = [], []
    if mode == 'rule':
        for y in nn: q = np.flatnonzero(act & act[y]); I.append(q); J.append(y[q])
    for y in dd: q = np.flatnonzero(act & (s == s[y]) & (rng.random(N) < 1-exp(-K))); I.append(q); J.append(y[q])
    I, J = np.concatenate(I), np.concatenate(J); k, lab = connected_components(coo_matrix((np.ones(len(I), np.int8), (I, J)), (N, N)), directed=False)
    s = np.where((rng.random(k) < .5)[lab] & act, 3-c-s, s)
    if t >= sweeps//5: eta.append(np.mean([(s == s[y]).mean() for y in dd])); S = V[s]; st.append(((S*sign[:, None]).mean(0)**2).sum()); un.append((S.mean(0)**2).sum())
if mode == 'rule': assert all((s != s[y]).all() for y in nn)
def me(z): z = np.array(z); b = z[:len(z)//10*10].reshape(10, -1).mean(1); return '%.4f +- %.4f' % (b.mean(), b.std()/3)
print('RESULT %s L = %d K = %.3f : agreement %s | staggered |M|^2 %s | uniform %s' % (mode, L, K, me(eta), me(st), me(un)))
if len(sys.argv) > 5:       # one layer; the sublattice and the colour with the largest majority are shown as "even points" and "colour 1"
    n = [np.bincount(s[sign == g], minlength=3) for g in (1, -1)]; odd = int(n[1].max() > n[0].max()); o = np.argsort(-n[odd], kind='stable')
    name = np.empty(3, int); name[o] = [1, 2, 3]
    for row in name[s].reshape((L,)*3)[odd]: print('PICTURE', ''.join(map(str, row)))

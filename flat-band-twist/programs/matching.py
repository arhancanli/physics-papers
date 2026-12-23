# The two finite-dimensional facts in the proof of Theorem 1.8 (M = 4), on random inputs.  (1) J_v = -i(2 n_v - 1) is real, antisymmetric and orthogonal in a
# real basis of the two-particle space, and x_ab = (J_v)_ab^2 has row sums 1 and sum at most 1 over every triple.  (2) Lemma 7.2: the linear program over
# the 15 perfect matchings has a solution of total weight at most 1.  usage: matching.py [control]   (control: vectors s whose sum is not zero)
import sys, itertools, numpy as np
from scipy.optimize import linprog
from electrons import annihilate
rng = np.random.default_rng(7); A = annihilate(4, 2); S = list(itertools.combinations(range(4), 2)); r = 2**-.5; B = np.zeros((6, 6), complex); wrong = 'control' in sys.argv
for q, (p, pp, sg) in enumerate((((0, 1), (2, 3), 1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), 1))): B[S.index(p), 2*q], B[S.index(pp), 2*q], B[S.index(p), 2*q+1], B[S.index(pp), 2*q+1] = r, sg*r, 1j*r, -1j*sg*r
err = 0; tri = 0
for _ in range(300):
    v = rng.normal(size=4)*np.exp(rng.normal(size=4)) + 1j*rng.normal(size=4); v /= np.linalg.norm(v); a = np.tensordot(v.conj(), A, 1); J = B.conj().T@(-1j*(2*a.conj().T@a - np.eye(6)))@B; x = J.real**2
    err = max(err, abs(J.imag).max(), abs(J+J.T).max(), abs(J@J.T.conj()-np.eye(6)).max(), abs(x.sum(1)-1).max()); tri = max(tri, max(x[a, b]+x[a, c]+x[b, c] for a, b, c in itertools.combinations(range(6), 3)))
E = list(itertools.combinations(range(6), 2))
def pm(v): return [[]] if not v else [[(v[0], b)] + m for b in v[1:] for m in pm([c for c in v[1:] if c != b])]
PM = pm(list(range(6))); C = np.array([[e in P for e in E] for P in PM], float); top = 0
for t in range(2000):
    s = rng.normal(size=6)*np.exp((t % 3)*rng.normal(size=6)); s = np.repeat(rng.normal(size=3), 2) if t % 5 == 0 else np.array([1, 1, 1, -1, -1, -1.]) + rng.normal(size=6)*10.**(-(t % 4)) if t % 5 == 1 else s
    if not wrong: s = s - s.mean()
    s /= np.linalg.norm(s); top = max(top, linprog(np.ones(15), A_ub=-C, b_ub=[-2*sum(s[a]*s[b] for a, b in P) for P in PM], bounds=[(0, None)]*15, method='highs').fun)
if wrong: print('REFUSED: total weight above 1 is needed if the sum of s is not zero' if top > 1+1e-6 else 'accepted'); sys.exit(1)
ok = len(PM) == 15 and err < 1e-12 and tri < 1+1e-12 and top < 1+1e-9; print(f'RESULT matching: J real, antisymmetric, orthogonal, row sums 1, triples at most 1: {err < 1e-12 and tri < 1+1e-12}; 2000 linear programs, largest total weight {top:.6f}'); sys.exit(int(not ok))

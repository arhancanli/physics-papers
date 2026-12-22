"""Exact (rational) check of the identities used in Section 10: the sum of Q_mu^2, the amplitudes 2/3 and 1/3, the
quantum numbers of the intermediate states, c_Phi, Delta = 7/12, and the excitation energies on a rational grid of (u, j).
All of them are proved by hand in the paper."""
import sys
from fractions import Fraction as Fr
import numpy as np

D = 64


def letter(p, dagger):
    M = np.zeros((D, D), dtype=object)
    for s in range(D):
        if (s >> p & 1) != dagger:
            M[s ^ (1 << p), s] = (-1)**bin(s & ((1 << p)-1)).count('1')
    return M


c, cd = [letter(p, 0) for p in range(6)], [letter(p, 1) for p in range(6)]
E = lambda a, b: cd[a]@c[b]+cd[a+3]@c[b+3]
N = sum(E(a, a) for a in range(3))
z = sum(cd[a]@c[a]-cd[a+3]@c[a+3] for a in range(3))
up = sum(cd[a]@c[a+3] for a in range(3))
dn = sum(cd[a+3]@c[a] for a in range(3))
S2 = (z@z+2*(up@dn+dn@up))*Fr(1, 4)
L2 = -sum((E(a, b)-E(b, a))@(E(a, b)-E(b, a)) for a, b in ((0, 1), (0, 2), (1, 2)))
t = 2*E(2, 2)-E(0, 0)-E(1, 1)
QQ = (E(0, 0)-E(1, 1))@(E(0, 0)-E(1, 1))+t@t*Fr(1, 3)+sum((E(a, b)+E(b, a))@(E(a, b)+E(b, a)) for a, b in ((0, 1), (0, 2), (1, 2)))
tests = []


def test(name, ok):
    tests.append(bool(ok))
    print(('ok    ' if ok else 'WRONG ')+name)


test('sum Q_mu^2 = 10 N - (5/3) N^2 - 4 S^2 - L^2', np.all(QQ == 10*N-N@N*Fr(5, 3)-4*S2-L2))
test('control: the same with 3 S^2 in place of 4 S^2 is refused', not np.all(QQ == 10*N-N@N*Fr(5, 3)-3*S2-L2))
P = [cd[a]@cd[a+3] for a in range(3)]
vac = np.zeros(D, dtype=object)
vac[0] = 1
f2, f4 = sum(P)@vac, (P[1]@P[2]+P[0]@P[2]+P[0]@P[1])@vac          # squared norm 3 each
W = np.array([[Fr(int(f4@(cd[p]@cd[q]@f2)), 3) for q in range(6)] for p in range(6)])
test('equal type, creators: 6 words with |amplitude| 2/3, the others 0', sorted(abs(x) for x in W.ravel())[-6:] == [Fr(2, 3)]*6 and sum(x != 0 for x in W.ravel()) == 6)
A = [[[Fr(int(f@(x[p]@y[q]@f)), 3) for q in range(6)] for p in range(6)] for f in (f2, f4) for x, y in ((cd, c), (c, cd))]
want = [Fr(1, 3), Fr(2, 3), Fr(2, 3), Fr(1, 3)]
test('mixed words: weights 1/3 and 2/3, diagonal', all(A[k][p][q] == (want[k] if p == q else 0) for k in range(4) for p in range(6) for q in range(6)))
V = [M@f for f in (f2, f4) for M in c+cd]
test('the states c f, c* f have L = 1, S = 1/2', all(np.all(L2@v == 2*v) and np.all(S2@v == v*Fr(3, 4)) for v in V))
test('c_Phi = 4', Fr(2*int(f2@(sum(c[a+3]@c[a] for a in range(3))@f4)), 3) == 4)
r = Fr(10, 3)/10
test('Delta_0 = 7/12 at U = J = 0', 1+r/4-2*r/(1+r) == Fr(7, 12))
terms = {'0 1S': (9, 0, 0), '1 2P': (4, Fr(3, 4), 2), '2 3P': (1, 2, 2), '2 1D': (1, 0, 6), '3 4S': (0, Fr(15, 4), 0), '3 2P': (0, Fr(3, 4), 2), '3 2D': (0, Fr(3, 4), 6)}
listed = {'0 1S': lambda u, j: Fr(40, 3)+4*(u-3*j), '1 2P': lambda u, j: 10+Fr(3, 2)*u-7*j, '2 3P': lambda u, j: 10-5*j, '2 1D': lambda u, j: 6-3*j,
          '3 4S': lambda u, j: Fr(40, 3)-u/2-6*j, '3 2P': lambda u, j: Fr(10, 3)-u/2-j, '3 2D': lambda u, j: Fr(22, 3)-u/2-3*j}
grid = [(Fr(i, 6), Fr(k, 18)) for i in range(41) for k in range(41) if 3*Fr(k, 18) <= Fr(i, 6) and Fr(i, 12)+Fr(k, 18) < Fr(10, 3)]
exc = {(k, u, j): ((u-3*j)/2+Fr(5, 3))*(n-1)+(2-j)*(2*s+Fr(l)/2) for u, j in grid for k, (n, s, l) in terms.items()}
test(f'excitation energies agree with the list and are positive on {len(grid)} grid points of the window', all(v == listed[k](u, j) and v > 0 for (k, u, j), v in exc.items()))
print(f'RESULT exact_identities: {len(tests)} tests, failures {tests.count(False)}')
sys.exit(tests.count(False))

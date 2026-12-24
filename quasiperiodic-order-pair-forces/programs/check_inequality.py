"""Exact test of Lemma 5.1 (inequalities (5.1), (5.2), (5.3)) in rational arithmetic.
Every sequence d in {-1,0,1}^n with n <= 9 is tried, for three potentials V(r) = g^r / r^s."""
import itertools
from fractions import Fraction as F

def test(g, s, nmax):
    V = [None] + [g**r / F(r)**s for r in range(1, nmax + 4)]
    curv = [None] + [V[r] - 2*V[r+1] + V[r+2] for r in range(1, nmax + 2)]
    assert all(curv[r] >= (1-g)**2 * V[r] for r in range(1, nmax + 2))          # (5.2)
    count = bad = equal = 0
    for n in range(2, nmax + 1):
        for d in itertools.product((-1, 0, 1), repeat=n):
            A = [i for i in range(n) if d[i]]
            if len(A) < 2:
                continue
            side = {A[0]: 0}                      # side 1 = S, side 0 = the rest of A
            like = []
            for p, q in zip(A, A[1:]):
                same = d[p] == d[q]
                side[q] = side[p] ^ int(same)
                if same:
                    like.append(q - p)
            star = [(-d[p] if side[p] else d[p]) for p in A]
            assert all(a == -b for a, b in zip(star, star[1:]))
            X = U = F(0)
            for i, p in enumerate(A):
                for q in A[i+1:]:
                    if side[p] != side[q]:
                        X += V[q-p] * d[p] * d[q]
                        U += V[q-p]
            Y = sum((curv[a] for a in like), F(0))
            Z = sum((V[a] for a in like), F(0))
            count += 1
            bad += (X < Y) or (U * (1-g)**2 > Z)   # (5.1) and (5.3)
            equal += bool(like) and X == Y
    return count, bad, equal

total = 0
for g, s in [(F(1, 2), 2), (F(9, 10), 2), (F(1, 5), 3)]:
    c, b, e = test(g, s, 9)
    total += b
    print(f"g={g} s={s}: sequences {c}, violations {b}, equality in (5.1) with a like gap {e} times")
print("RESULT", "PASSED" if total == 0 else "FAILED")

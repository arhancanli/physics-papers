"""Random tests for the inequality for four-fold covers, Z(Q_ab) Z(Q)^2 <= Z(Q_a) Z(Q_b) Z(Q_c) (false in general, see fourcover.py), and for the
two-cover inequality Z(Q_a) <= Z(Q)^2.  400 random 4-regular bipartite multigraphs Q with 2 to 6 vertices and random labels in (Z/2)^2; Z = exact number
of ice configurations.  The tests find no violation. This shows only that small random graphs do not see the counterexample.  Imports nothing of ours."""
import itertools, random, sys
from collections import defaultdict

def Z(n, bonds):
    """n vertices A and n vertices B, every bond (a, b) joins an A to a B; the A are added one by one, the state is the number of arrows into each B"""
    at = defaultdict(list); left = [0]*n; state = {(0,)*n: 1}
    for a, b in bonds: at[a].append(b); left[b] += 1
    for a in range(n):
        choice = defaultdict(int); new = defaultdict(int)
        for b in at[a]: left[b] -= 1
        for i, j in itertools.combinations(range(4), 2):
            c = [0]*n; c[at[a][i]] += 1; c[at[a][j]] += 1; choice[tuple(c)] += 1
        for s, w in state.items():
            for c, m in choice.items():
                t = tuple(x+y for x, y in zip(s, c))
                if all(x <= 2 <= x+l for x, l in zip(t, left)): new[t] += w*m
        state = new
    return state[(2,)*n]

def cover(n, bonds, labels, k):
    G = list(itertools.product((0, 1), repeat=k)); no = {g: i for i, g in enumerate(G)}; r = len(G)
    return n*r, [(a*r+no[g], b*r+no[tuple((x+y) % 2 for x, y in zip(g, v))]) for (a, b), v in zip(bonds, labels) for g in G]

rnd = random.Random(5); below = equal = above = two = 0
for _ in range(400):
    n = rnd.choice([1, 2, 2, 3]); ends = [b for b in range(n) for _ in range(4)]; rnd.shuffle(ends); bonds = [(i//4, b) for i, b in enumerate(ends)]
    v = [(rnd.randrange(2), rnd.randrange(2)) for _ in bonds]; q = Z(n, bonds); z4 = Z(*cover(n, bonds, v, 2))
    za, zb, zc = (Z(*cover(n, bonds, [(f(x),) for x in v], 1)) for f in (lambda x: x[0], lambda x: x[1], lambda x: (x[0]+x[1]) % 2))
    d = z4*q*q-za*zb*zc; below += d < 0; equal += d == 0; above += d > 0; two += (za > q*q)+(zb > q*q)+(zc > q*q)
print(f'four-fold covers of 400 random graphs with 2 to 6 vertices: smaller {below}, equal {equal}, violated {above}')
print(f'two-fold covers of the same graphs: 1200 cases, violated {two}')
print('RESULT random graphs: no violation among them' if not above and not two else 'A VIOLATION WAS FOUND'); sys.exit(int(above+two > 0))

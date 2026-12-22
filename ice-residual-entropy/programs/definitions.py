"""Exact tests of the definitions and of the two inequalities on small graphs (integers and fractions).
1. The edge lists of the paper describe the networks built from crystal coordinates.
2. Counts of ice configurations on small periodic crystals, and Z = 2^E (3/8)^V f.
3. Two-fold covers: Z(cover) <= Z(base)^2 on 300 random 4-regular multigraphs with loops, multiple bonds and loose bonds.
   Control: with the rule "one or three arrows leave" the inequality must fail somewhere.
4. Pieces of columns: f(R+0)/f(R) grows with R; f(cut) <= f(uncut) <= 2 f(cut) for a cut bond."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from networks import crystal, det3, quotient, Z, f, vertex_sum, out
bad = 0
def check(ok, text):
    global bad
    bad += not ok; print('ok  ' if ok else 'FAIL', text)
add = lambda a, b: tuple(x+y for x, y in zip(a, b)); sub = lambda a, b: tuple(x-y for x, y in zip(a, b))

# 1. relabel the crystal: Ic: A(t) ~ B(t), B(t+t1), B(t+t2), B(t+t3); Ih: A1 ~ B1 + {0,t1,t2}, A1 ~ A2, A2 ~ B2 + {0,t1,t2}, B2(t) ~ B1(t+t3)
nb = crystal('C')[2]; l = [t for _, t in nb[0]]; check(abs(det3([sub(x, l[0]) for x in l[1:]])) == 1, 'Ic: A(t) is joined to B(t), B(t+t1), B(t+t2), B(t+t3) with t1, t2, t3 a basis of the translations')
L, P, nb = crystal('H')
def split(a):
    by = {}; [by.setdefault(j, []).append(t) for j, t in nb[a]]
    return next((j, sorted(v)) for j, v in by.items() if len(v) == 3)+next((j, v[0]) for j, v in by.items() if len(v) == 1)
B1, tl, A2, v = split(0); b1 = tl[0]; t1, t2 = sub(tl[1], b1), sub(tl[2], b1); B2, tl2, _, _ = split(A2); pos = [add(v, x) for x in tl2]
side = lambda j, t: tuple(round(P[j][k]+sum(t[i]*L[i][k] for i in range(3)), 6) for k in (0, 1))
b2 = next(t for t in pos if side(B2, t) == side(B1, b1)); j, u = split(B2)[2:]
check(set(pos) == {b2, add(b2, t1), add(b2, t2)} and j == B1 and sub(add(b2, u), b1) == (0, 0, 1) and abs(det3([t1, t2, (0, 0, 1)])) == 1,
      'Ih: A1 ~ B1+{0,t1,t2}, A1 ~ A2, A2 ~ B2+{0,t1,t2}, B2(t) ~ B1(t+t3), t1, t2, t3 a basis')

# 2.
for lat, name, M in (('H', 'Ih, 8 oxygens, orthorhombic cell', [(1, 0, 0), (1, 2, 0), (0, 0, 1)]), ('C', 'Ic, 8 oxygens, cubic cell', [(-1, 1, 1), (1, -1, 1), (1, 1, -1)]),
                     ('H', 'Ih, 16 oxygens, 2x2x1 cells', [(2, 0, 0), (0, 2, 0), (0, 0, 1)]), ('H', 'Ih, 12 oxygens', [(1, -1, 0), (1, 2, 0), (0, 0, 1)]),
                     ('C', 'Ic, 16 oxygens, 2x2x2 cells', [(2, 0, 0), (0, 2, 0), (0, 0, 2)])):
    V, E = quotient(crystal(lat)[2], M); z = Z(V, E); check(len(E) == 2*V and z == 2**len(E)*F(3, 8)**V*f(V, E), f'{name}: {z} configurations, Z = 2^E (3/8)^V f')

# 3.
r = random.Random(5); viol = eq = wrong = 0; odd = lambda b, l: 1 if len(b)+len(l) == 4 and out(b, l) in (1, 3) else 0
for _ in range(300):
    n = r.randint(2, 5); st = [v for v in range(n) for _ in range(4)]; r.shuffle(st); k = r.choice([0, 0, 2, 4]); loose = st[:k]; st = st[k:]
    E = [(st[2*i], st[2*i+1]) for i in range(len(st)//2)]; tw = [r.randint(0, 1) for _ in E]
    cover = 2*n, [(x+n*s, y+n*(s ^ t)) for (x, y), t in zip(E, tw) for s in (0, 1)], [v+n*s for v in loose for s in (0, 1)]
    a, b = Z(*cover), Z(n, E, loose)**2; viol += a > b; eq += a == b
    wrong += vertex_sum(cover[0], cover[1], odd, cover[2]) > vertex_sum(n, E, odd, loose)**2
check(viol == 0, f'two-fold covers: 300 random cases, {viol} violations, {eq} equalities')
check(wrong > 0, f'control: with one or three arrows out instead of two the inequality fails in {wrong} of the 300 cases')

# 4.
def piece(lat, cols, T):
    ix = {(c, l, s): i for i, (c, l, s) in enumerate((c, l, s) for c in cols for l in range(T) for s in 'BA')}; E = []; loose = []
    for (j, k) in cols:
        for l in range(T):
            for d in ((0, 0), (1, 0), (0, 1)):
                c = (j+d[0], k+d[1]); (E.append((ix[(j, k), l, 'A'], ix[c, l, 'B'])) if c in cols else loose.append(ix[(j, k), l, 'A']))
            loose += [ix[(j, k), l, 'B'] for d in ((-1, 0), (0, -1)) if (j+d[0], k+d[1]) not in cols]
            up = 'A' if lat == 'C' or l % 2 == 0 else 'B'; low = 'B' if lat == 'C' or l % 2 == 1 else 'A'
            if l+1 < T: E.append((ix[(j, k), l, up], ix[(j, k), l+1, low]))
            else: loose.append(ix[(j, k), l, up])
            if l == 0: loose.append(ix[(j, k), 0, 'B'])
    return len(ix), E, loose
r = random.Random(3); past = [(-1, 0), (0, -1), (1, -1), (-1, -1), (-2, 0)]; viol = 0; cuts = 0
ff = lambda lat, cols, T: f(*piece(lat, sorted(cols), T)) if cols else F(1)
for lat in 'HC':
    for T in (2, 3):
        for _ in range(12):
            big = [c for c in past if r.random() < .7][:4]; small = [c for c in big if r.random() < .5]
            viol += ff(lat, small+[(0, 0)], T)/ff(lat, small, T) > ff(lat, big+[(0, 0)], T)/ff(lat, big, T)
        V, E, loose = piece(lat, [(0, 0), (1, 0), (0, 1)], T); whole = f(V, E, loose)
        for i, (x, y) in enumerate(E): c = f(V, E[:i]+E[i+1:], loose+[x, y]); cuts += not c <= whole <= 2*c
check(viol == 0, f'columns: 48 nested pairs, {viol} violations of monotonicity'); check(cuts == 0, f'cut bonds: {cuts} violations')
print('RESULT definitions: all tests passed' if not bad else 'FAILED'); sys.exit(int(bool(bad)))

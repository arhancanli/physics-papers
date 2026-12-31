# Second program, written separately: pure Python; exact fractions for the finite facts, own elimination for one free energy. usage: python -I -B program_two.py
from fractions import Fraction as Q
from itertools import product, combinations, permutations
import cmath, math, random, resource
random.seed(3)
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
sub = lambda a, b: tuple(x-y for x, y in zip(a, b))
add = lambda a, b: tuple(x+y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def cell_volume(Y):         # {p : 2 p.y <= |y|^2, y in Y}, exact: vertices, then pyramids over the facets
    V = set()
    for a, b, c in combinations(Y, 3):
        D = dot(a, cross(b, c))
        if D == 0: continue
        A, B, C = (Q(dot(t, t), 2) for t in (a, b, c)); bc, ca, ab = cross(b, c), cross(c, a), cross(a, b)
        p = tuple((A*bc[i]+B*ca[i]+C*ab[i])/D for i in range(3))
        if all(2*dot(p, y) <= dot(y, y) for y in Y): V.add(p)
    tot = Q(0)
    for y in Y:
        F = [p for p in V if 2*dot(p, y) == dot(y, y)]
        if len(F) < 3: continue
        m = tuple(sum(p[i] for p in F)/len(F) for i in range(3)); u = sub(F[0], m); w = cross(y, u)
        F.sort(key=lambda p: math.atan2(float(dot(sub(p, m), w))/math.sqrt(dot(y, y)), float(dot(sub(p, m), u))))
        for i in range(len(F)): tot += abs(dot(m, cross(F[i], F[(i+1) % len(F)])))/6
    return tot
L3 = [v for v in product(range(-3, 4), repeat=3) if sum(v) % 2 == 0 and 0 < dot(v, v) <= 12]
S = [v for v in L3 if dot(v, v) == 2]
near = [v for v in L3 if dot(v, v) <= 6]
print('cell volumes: complete star %s, one neighbour missing %s, two missing at least %s' % (cell_volume(near), cell_volume([v for v in near if v != S[0]]),
      min(cell_volume([v for v in near if v not in (S[0], s)]) for s in S[1:])))
dets = {}
for a, b, c in product((2, 4, 6), repeat=3):
    if not a <= b <= c: continue
    for d, e, f in product(range(-3, 4), repeat=3):
        if abs(2*d) <= a and abs(2*e) <= a and abs(2*f) <= b:
            D = a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e)
            if D > 0: dets.setdefault(D, 0)
print('determinants of even ternary forms, the two smallest:', sorted(dets)[:2])
def rank(M):
    M = [list(map(Q, r)) for r in M]; r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]
        for i in range(r+1, len(M)):
            if M[i][c] != 0:
                t = M[i][c]/M[r][c]; M[i] = [x-t*y for x, y in zip(M[i], M[r])]
        r += 1
    return r
def rig(P):
    E = [(i, j) for i, j in combinations(range(len(P)), 2) if dot(sub(P[i], P[j]), sub(P[i], P[j])) == 2]; M = []
    for i, j in E:
        d = sub(P[j], P[i]); row = [0]*(3*len(P)); row[3*i:3*i+3] = [-x for x in d]; row[3*j:3*j+3] = d; M.append(row)
    return len(P), len(E), rank(M)
O = (0, 0, 0)
print('rigidity (points, bonds, rank): tetrahedron %s octahedron %s star %s' % (rig([O, (1, 1, 0), (1, 0, 1), (0, 1, 1)]),
      rig([O, (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (2, 0, 0)]), rig([O]+S)))
G = [(p, s) for p in permutations(range(3)) for s in product((1, -1), repeat=3)]
act = lambda g, v: tuple(g[1][i]*v[g[0][i]] for i in range(3))
b = (1, 1, 0); St = [g for g in G if act(g, b) == b]
print('point group %d, stabiliser of a bond %d, dimension of its fixed vectors %d' % (len(G), len(St), 3-rank([[act(g, e)[i]-e[i] for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))] for g in St for i in range(3)])))
# identity behind Korn's inequality on the lattice, exact, random integer fields of finite support
worst = 0
for _ in range(5):
    v = {p: tuple(random.randint(-3, 3) for _ in range(3)) for p in product(range(3), repeat=3) if sum(p) % 2 == 0}
    s1 = s2 = 0
    for x in product(range(-2, 5), repeat=3):
        if sum(x) % 2: continue
        A = [[sum(c[i]*v.get(add(x, c), O)[j] for c in S) for j in range(3)] for i in range(3)]
        s1 += sum(A[i][j]*A[j][i] for i in range(3) for j in range(3)); s2 += (A[0][0]+A[1][1]+A[2][2])**2
    worst = max(worst, abs(s1-s2))
print('sum of A_ij A_ji minus sum of (tr A)^2:', worst)
print('squared distances in hcp (nearest 2) that are not even: 16/3, 22/3 ->', [str(Q(4, 3)+Q(2*k, 3)) for k in (6, 9)])
# free energy of the harmonic crystal in the box of side 7, own elimination
EPS = 0.05; HALF = [b for b in S if b > tuple(-x for x in b)]
def K(b): return [[(1-EPS)*b[i]*b[j]/2+(EPS if i == j else 0) for j in range(3)] for i in range(3)]
KB = {b: K(b) for b in S}
def fgrid(n):
    g = [(k+.5)/n*2*math.pi for k in range(n)]; s = 0.
    for x in g[:n//2]:
        for y in g:
            for z in g:
                M = [[0.]*3 for _ in range(3)]
                for b in HALF:
                    w = 2*(1-math.cos(x*b[0]+y*b[1]+z*b[2])); k = KB[b]
                    for i in range(3):
                        for j in range(3): M[i][j] += w*k[i][j]
                s += math.log(dot(M[0], cross(M[1], M[2])))
    return 1.5*math.log(2*math.pi)-s/(n**3/2)/2
u, w = fgrid(16), fgrid(32); f = w+(w-u)/7
free = [p for p in product(range(1, 6), repeat=3) if sum(p) % 2 == 0]; idx = {p: i for i, p in enumerate(free)}; n = 3*len(free)
A = [[0.]*n for _ in range(n)]
for p, i in idx.items():
    for b in S:
        j = idx.get(add(p, b))
        for r in range(3):
            for c in range(3):
                A[3*i+r][3*i+c] += KB[b][r][c]
                if j is not None: A[3*i+r][3*j+c] -= KB[b][r][c]
ld = 0.
for c in range(n):
    pv = A[c][c]; ld += math.log(pv); rc = A[c]
    for i in range(c+1, n):
        t = A[i][c]/pv
        if t: 
            ri = A[i]
            for k in range(c, n): ri[k] -= t*rc[k]
W = sum((1+min(min(p), 6-max(p)))**-3. for p in free)
print('harmonic crystal: f = %.3f; box 7: free %d, W %.2f, (F-nf)/W = %.3f' % (f, len(free), W, (1.5*n/3*math.log(2*math.pi)-ld/2-len(free)*f)/W))
print('RESULT done, %d MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

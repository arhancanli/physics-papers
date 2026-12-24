# Exact checks (integers and fractions) of the finite algebraic facts used in Sections 2, 3 and 5 of the paper.
# They are no part of the proof: every fact is also proved or easy to check by hand. Python 3.8 or newer, no packages, about one second.
from fractions import Fraction as Q
from itertools import product, combinations
import random
random.seed(1)
def ok(name, cond):
    print(('PASS  ' if cond else 'FAIL  ') + name)
    if not cond: raise SystemExit(1)
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
sub = lambda a, b: tuple(x-y for x, y in zip(a, b))
# --- lattice (Section 2.1)
L = [v for v in product(range(-6, 7), repeat=3) if sum(v) % 2 == 0]
S = [v for v in L if dot(v, v) == 2]
ok('12 shortest vectors; all squared lengths even', len(S) == 12 and all(dot(v, v) % 2 == 0 for v in L))
ok('every v != 0 has b in S with v.b >= 2 (box |v_i| <= 6)', all(max(dot(v, b) for b in S) >= 2 for v in L if any(v)))
half = [tuple(Q(2*k+1, 2) for k in t) for t in product(range(-4, 4), repeat=3)]
ok('dual lattice: vectors with even integer squared length lie in the lattice (box)',
   all(dot(v, v).denominator != 1 for v in half) and all((dot(v, v) % 2 == 0) == (sum(v) % 2 == 0) for v in product(range(-5, 6), repeat=3)))
# --- cells (Section 2.2): two tetrahedra and one octahedron per site
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
T1 = [(0,0,0),(1,1,0),(1,0,1),(0,1,1)]
O1 = [(0,0,0),(2,0,0),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1)]; m = (1,0,0)
vT = Q(abs(det3(T1[1], T1[2], T1[3])), 6)
faces = [f for f in combinations(O1, 3) if all(dot(sub(a, b), sub(a, b)) == 2 for a, b in combinations(f, 2))]
vO = sum(Q(abs(det3(sub(f[0], m), sub(f[1], m), sub(f[2], m))), 6) for f in faces)
ok('volumes 1/3 and 4/3; 8 faces; 2 tetrahedra + 1 octahedron = 2', vT == Q(1, 3) and vO == Q(4, 3) and len(faces) == 8 and 2*vT+vO == 2)
sT, sO = Q(1, 6), Q(1, 3)
ok('shares: bonds 2/6 + 2/3 = 1, sites 8 v/8 + 6 v/12 = 1, s_C edges = 3 v_C', 2*sT+2*sO == 1 and 8*vT/8+6*vO/12 == 1 and 6*sT == 3*vT and 12*sO == 3*vO)
# --- Voronoi cell in B_1, star of 0 contains the ball of radius 2/sqrt 3
vor = []
for a, b, c in combinations(S, 3):
    d = det3(a, b, c)
    if d:
        r = (1, 1, 1); p = tuple(Q(det3(*[tuple(r[i] if k == j else (a, b, c)[i][k] for k in range(3)) for i in range(3)]), d) for j in range(3))
        if all(dot(p, s) <= 1 for s in S): vor.append(p)
ok('Voronoi cell: largest squared norm of a vertex is 1', max(dot(p, p) for p in vor) == 1)
def dist2(face):
    u, w = sub(face[1], face[0]), sub(face[2], face[0]); n = (u[1]*w[2]-u[2]*w[1], u[2]*w[0]-u[0]*w[2], u[0]*w[1]-u[1]*w[0])
    return Q(dot(n, face[0])**2, dot(n, n))
ok('squared distance from a vertex to the opposite faces: 4/3 (tetrahedron and octahedron)', dist2(T1[1:]) == Q(4, 3) and all(dist2(f) == Q(4, 3) for f in faces if (0,0,0) not in f))
# --- lattice constant: P_0 and kappa (formula (2.3)); psi(l) = -1 + (l^2-2)^2/delta^2
for _ in range(50):
    a, d2, h = Q(random.randint(80, 120), 100), Q(1, random.randint(50, 5000)), Q(random.randint(1, 25), 100); s = 1-a*a
    P0 = 16*s/(a*d2)                                            # -sqrt2 psi'(a sqrt2)/a^2 with psi'(l) = 4 l (l^2-2)/delta^2
    assert P0 == -(4*2*a*(2*a*a-2)/d2)/(a*a)
    assert 2*a**3*P0-(-6+h)+6*(-1+(2*a*a-2)**2/d2) == (32*s-8*s*s)/d2-h
ok('formula for kappa at 50 random rational points', True)
# --- null Lagrangian (Sections 2.4, 3.4)
I3 = [[Q(i == j) for j in range(3)] for i in range(3)]
mat = lambda f: [[f(i, j) for j in range(3)] for i in range(3)]
mul = lambda A, B: mat(lambda i, j: sum(A[i][k]*B[k][j] for k in range(3)))
tr = lambda A: sum(A[i][i] for i in range(3)); det = lambda A: det3(*A)
sig2 = lambda A: (tr(A)**2-tr(mul(A, A)))/2
n = lambda B: tr(B)-2*sig2(B)+3*det(B)
def inv(A):
    d = det(A); cof = lambda i, j: A[(i+1) % 3][(j+1) % 3]*A[(i+2) % 3][(j+2) % 3]-A[(i+1) % 3][(j+2) % 3]*A[(i+2) % 3][(j+1) % 3]
    return mat(lambda i, j: cof(j, i)/d)
for _ in range(200):
    F = mat(lambda i, j: Q(random.randint(-9, 9), 7)); G = mat(lambda i, j: I3[i][j]+F[i][j])
    if det(G) != 0: assert n(inv(G))*det(G) == sig2(F)           # y = z + Fz, zeta = inverse map
    a, b, c, d = [random.randint(-5, 5) for _ in range(4)]; N = a*a+b*b+c*c+d*d
    if N:
        R = [[Q(x, N) for x in row] for row in ((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)), (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)), (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))]
        D = mat(lambda i, j: R[i][j]-I3[i][j]); hs = sum(x*x for row in D for x in row)
        assert mul(R, mat(lambda i, j: R[j][i])) == I3 and sig2(D) == hs/2 and n(R) == hs/2
ok('n(D zeta) = sigma_2(Du)/det(1+Du); sigma_2(R-1) = n(R) = |R-1|^2/2 for rational rotations', True)
# --- geometry of the scales (Section 5.3) and of the cutting (Section 3.2)
ok('3K/100 <= K^2/30 * 1/K, 1/K + 1/30 <= 1/15 for K >= 30, 0.62*200 + 75 <= 200', Q(3, 100) <= Q(1, 30) and Q(1, 30)+Q(1, 30) <= Q(1, 15) and Q(62, 100)*200+75 <= 200)
print('RESULT all checks passed')

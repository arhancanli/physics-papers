# EXACT (rational arithmetic, no rounding): the two-exchange vector N(p,q)eta of Section 7.
# (1) by 16 x 16 matrices and linear solves, (2) by the closed form (7.5) of the matrix M(p,q); comparison of both at rational points of the energy shell
#     e(p) = e(q) + 2, for all four rest-spin states; (3) N eta != 0: determinants; (4) the nucleus-nucleus part is exactly 0.
# All momenta lie in the x-z plane, so all matrices are real. Memory about 20 MB, a few seconds.
from fractions import Fraction as F
import resource
O, I1 = F(0), F(1)
def kron(A, B): return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def mul(A, B):
    Bt = list(zip(*B)); return [[sum((x*y for x, y in zip(r, c) if x and y), O) for c in Bt] for r in A]
def add(*Ms): return [[sum(t, O) for t in zip(*rows)] for rows in zip(*Ms)]
def sc(A, s): return [[x*s for x in r] for r in A]
def eye(n): return [[I1 if i == j else O for j in range(n)] for i in range(n)]
def T(A): return [list(r) for r in zip(*A)]
def solve(A, B):
    n = len(A); M = [list(A[i])+list(B[i]) for i in range(n)]
    for i in range(n):
        k = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[k] = M[k], M[i]; v = M[i][i]; M[i] = [x/v for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [x-f*y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]
def det(M):
    M = [list(r) for r in M]; d = I1
    for i in range(len(M)):
        k = next((r for r in range(i, len(M)) if M[r][i] != 0), None)
        if k is None: return O
        if k != i: M[i], M[k] = M[k], M[i]; d = -d
        d *= M[i][i]
        for r in range(i+1, len(M)):
            f = M[r][i]/M[i][i]; M[r] = [x-f*y for x, y in zip(M[r], M[i])]
    return d
def sig(v): return [[v[1], v[0]], [v[0], -v[1]]]                      # sigma.v for v = (x, z)
def D(v): x, z = v; return [[I1, O, z, x], [O, I1, x, -z], [z, x, -I1, O], [x, -z, O, -I1]]
I2, I4, I16 = eye(2), eye(4), eye(16)
U = [[O]*4 for _ in range(16)]
for j, (a, b) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))): U[4*a+b][j] = I1
def G(a, b): return solve(add(sc(I16, F(2)), sc(kron(D(a), I4), -I1), sc(kron(I4, D(b)), -I1)), U)
neg = lambda v: (-v[0], -v[1]); n2 = lambda v: v[0]**2+v[1]**2
def by_matrices(p, q, ep, eq):
    P = (p[0]+q[0], p[1]+q[1]); o = (O, O)
    Lp = sc(add(I4, sc(D(p), 1/ep)), F(1, 2)); Lm = sc(add(I4, sc(D(q), -1/eq)), F(1, 2)); Pr = kron(Lp, Lm); assert mul(Pr, Pr) == Pr
    nn = mul(Pr, add(G(p, o), G(o, q)))
    N = sc(mul(Pr, add(sc(add(G(P, o), G(neg(q), q)), 1/n2(q)), sc(add(G(o, P), G(p, neg(p))), 1/n2(p)))), 1/n2(P))
    return N, all(x == 0 for r in nn for x in r)
def closed_form(p, q, e):                                               # (7.5), e = e(q), e(p) = e+2; a 4 x 4 matrix on the two spins
    P = (p[0]+q[0], p[1]+q[1]); P2, p2, q2 = n2(P), n2(p), n2(q)
    s1 = lambda v: kron(sig(v), I2); s2 = lambda v: kron(I2, sig(v)); sq = s2(q)
    A1 = sc(add(sc(sq, F(2)), sc(mul(mul(s1(p), s1(P)), sq), 1/(e+3))), 1/((e+1)*P2))
    A2 = sc(add(sc(sq, 2/(e+1)), sc(s2(P), -I1)), 1/P2)
    A3 = sc(add(sc(sq, -(e+3)), sc(mul(mul(s1(p), s1(q)), sq), 1/(e+3))), 1/(4*(e+1)**2))
    A4 = sc(add(sc(sq, -(e-1)), sc(s2(p), e+1)), 1/(4*(e+1)**2))
    return sc(add(sc(add(A1, A3), 1/q2), sc(add(A2, A4), 1/p2)), 1/P2)
def lift(p, q, ep, eq):                                                 # columns a(chi) x b(chi'): basis of Ran L_+(p) x Ran L_-(q)
    a = I2+sc(sig(p), 1/(ep+1)); b = sc(sig(q), -1/(eq+1))+I2; return kron(a, b)
E2, q1, E1, p1 = F(13, 12), F(5, 12), F(37, 12), F(35, 12)
pts = [('A generic      ', (O, p1), (q1*F(3, 5), q1*F(4, 5)), E1, E2), ('B perpendicular', (O, p1), (q1, O), E1, E2), ('C obtuse       ', (O, p1), (q1*F(12, 13), -q1*F(5, 13)), E1, E2)]
def pyth(H):
    d = {}
    for a in range(1, H):
        for b in range(1, a): t = F(a, b); d[(t+1/t)/2] = (t-1/t)/2
    return d
d = pyth(60); more = sorted((e.denominator+(e+2).denominator, e) for e in d if e+2 in d and e != E2)[:2]
for k, (_, e) in enumerate(more): pts.append(('DE'[k]+' other energy ', (O, d[e+2]), (d[e]*F(3, 5), -d[e]*F(4, 5)), e+2, e))
ok = True
for name, p, q, ep, eq in pts:
    assert ep == eq+2 and ep*ep == 1+n2(p) and eq*eq == 1+n2(q)
    N, nn = by_matrices(p, q, ep, eq); M = closed_form(p, q, eq); B = lift(p, q, ep, eq)
    same = mul(T(B), N) == M
    s = [r[1]-r[2] for r in N]; v = sum(x*x for x in s)/2; dN = det(mul(T(N), N)); dM = det(M); P = (p[0]+q[0], p[1]+q[1])
    away = all(n2(w) not in (0, 8) for w in (p, q, P)); ok = ok and same and nn and v != 0 and dN != 0 and dM != 0 and away
    print('%s e(q)=%s e(p)=%s |p|^2=%s |q|^2=%s |p+q|^2=%s' % (name, eq, ep, n2(p), n2(q), n2(P)))
    print('   nucleus-nucleus part zero: %s; closed form (7.5) equals matrix result exactly: %s; none of the |.|^2 is 0 or 8: %s' % (nn, same, away))
    print('   singlet |N eta|^2 = %s = %.12e; det N^T N = %.6e; det M = %.6e' % (v if len(str(v)) < 45 else '(long fraction)', float(v), float(dN), float(dM)))
    if name[0] == 'A': print('   component (electron 1 upper up, electron 2 lower up) of N(up down - down up) = %s' % s[2])
    if name[0] == 'B':
        r2 = (eq+3)/(eq-1); c = (1/r2+4-r2)**2+16*r2; f = q1/(8*(eq+1)**5)
        good = dM == (f**4)*c; ok = ok and good; print('   det M equals the determinant in Remark 7.2 exactly: %s' % good)
print('RESULT %s, peak memory %.0f MB' % ('ok' if ok else 'FAIL', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

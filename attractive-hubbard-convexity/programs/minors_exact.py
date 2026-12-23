# Program 1: states as matrices W, polynomials F(Z) = sum W_XY det Z_XY. Fractions only (standard library); floating point only proposes trial vectors.
# usage: python minors_exact.py            all tests, last line RESULT ...
#        python minors_exact.py control X  X = flux, neighbour, nonbipartite, repulsion: one hypothesis altered; must end with REFUSED, exit status 3
import sys, random, resource
from fractions import Fraction as Q
from itertools import combinations
R = random.Random(23122026)
def limit():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 600: print('STOP memory', m); sys.exit(4)
class C:                                                    # complex numbers with rational parts
    __slots__ = ('r', 'i')
    def __init__(s, r, i=0): s.r, s.i = Q(r), Q(i)
    def __add__(s, o): o = o if isinstance(o, C) else C(o); return C(s.r + o.r, s.i + o.i)
    __radd__ = __add__
    def __neg__(s): return C(-s.r, -s.i)
    def __sub__(s, o): return s + (-o if isinstance(o, C) else C(-o))
    def __mul__(s, o): o = o if isinstance(o, C) else C(o); return C(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
    __rmul__ = __mul__
    def conj(s): return C(s.r, -s.i)
    def inv(s): d = s.r * s.r + s.i * s.i; return C(s.r / d, -s.i / d)
    def __eq__(s, o): o = o if isinstance(o, C) else C(o); return s.r == o.r and s.i == o.i
def mul(A, B): return [[sum((a * b for a, b in zip(r, c)), C(0)) for c in zip(*B)] for r in A]
def star(A): return [[a.conj() for a in c] for c in zip(*A)]
def det(A):
    if not A: return C(1)
    if len(A) == 1: return A[0][0]
    return sum(((A[0][j] if j % 2 == 0 else -A[0][j]) * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A))), C(0))
def subs(V, M): return list(combinations(range(V), M))
def compound(B, M): S = subs(len(B), M); return [[det([[B[x][y] for y in Y] for x in X]) for Y in S] for X in S]
def eye(n): return [[C(int(i == j)) for j in range(n)] for i in range(n)]
def unit_state(V, only=None): return {M: [[C(int(i == j and only in (None, M))) for j in range(len(subs(V, M)))] for i in range(len(subs(V, M)))] for M in range(V + 1)}
def hop(V, W, B): return {M: mul(mul(compound(B, M), W[M]), star(compound(B, M))) for M in W}        # B for up, conj(B) for down
def att(V, W, x, k): return {M: [[W[M][i][j] * (k if x in X and x in Y else 1) for j, Y in enumerate(subs(V, M))] for i, X in enumerate(subs(V, M))] for M in W}
def pairs(V, W, u, add):                                     # sum_x u_x c*_{x up} c*_{x down} (add) or its adjoint (remove)
    N = {M: [[C(0)] * len(subs(V, M)) for _ in subs(V, M)] for M in range(V + 1)}
    for M in range(V):
        S, T = subs(V, M), subs(V, M + 1); ix = {t: i for i, t in enumerate(T)}
        for x in range(V):
            if u[x] == 0: continue
            for i, X in enumerate(S):
                if x in X: continue
                X1 = tuple(sorted(X + (x,))); sx = (-1) ** X1.index(x)
                for j, Y in enumerate(S):
                    if x in Y: continue
                    Y1 = tuple(sorted(Y + (x,))); s = sx * (-1) ** Y1.index(x) * u[x]
                    if add: N[M + 1][ix[X1]][ix[Y1]] = N[M + 1][ix[X1]][ix[Y1]] + W[M][i][j] * s
                    else: N[M][i][j] = N[M][i][j] + W[M + 1][ix[X1]][ix[Y1]] * s
    return N
def lin(W, N, c=1): return {M: [[a + b * c for a, b in zip(r, s)] for r, s in zip(W[M], N[M])] for M in W}
def F(V, W, Z): return sum((W[M][i][j] * det([[Z[x][y] for y in Y] for x in X]) for M in W for i, X in enumerate(subs(V, M)) for j, Y in enumerate(subs(V, M))), C(0))
def rq(a=4): return Q(R.randint(-3 * a, 3 * a), a)
def rmat(V): return [[C(rq(), rq()) for _ in range(V)] for _ in range(V)]
def rherm(V): A = rmat(V); return [[(A[i][j] + A[j][i].conj()) * Q(1, 2) for j in range(V)] for i in range(V)]
def rpos(V): A = rmat(V); P = mul(star(A), A); return [[P[i][j] + int(i == j) for j in range(V)] for i in range(V)]
def rgate(V): B = rmat(V); return [[B[i][j] * Q(1, 3) + int(i == j) for j in range(V)] for i in range(V)]
def gates(V, W, n, sg=1):
    for _ in range(n):
        W = hop(V, W, rgate(V))
        for x in range(V): W = att(V, W, x, (1 + Q(R.randint(0, 12), 4)) ** sg)
    return W
def polyrem(a, b):
    a = a[:]
    while len(a) >= len(b):
        f = a[-1] / b[-1]
        for i in range(len(b)): a[len(a) - len(b) + i] -= f * b[i]
        a.pop()
    while a and a[-1] == 0: a.pop()
    return a
def nonreal(p):
    """number of distinct zeros that are not real, by Sturm's theorem; p = coefficients, lowest first"""
    while p and p[-1] == 0: p = p[:-1]
    if len(p) <= 1: return 0
    ch = [p, [i * c for i, c in enumerate(p)][1:]]
    while True:
        r = polyrem(ch[-2], ch[-1])
        if not r: break
        ch.append([-c for c in r])
    var = lambda s: sum(a * b < 0 for a, b in zip(s, s[1:]))
    return (len(p) - 1) - (len(ch[-1]) - 1) - (var([c[-1] * (-1) ** (len(c) - 1) for c in ch]) - var([c[-1] for c in ch]))
def interp(f, n):                                            # coefficients of a polynomial of degree <= n from values at 0..n
    out = [Q(0)] * (n + 1)
    for i in range(n + 1):
        num = [Q(1)]; d = Q(1)
        for j in range(n + 1):
            if j != i: num = [(num[k - 1] if k else 0) - j * (num[k] if k < len(num) else 0) for k in range(len(num) + 1)]; d *= i - j
        out = [a + f[i] * b / d for a, b in zip(out, num)]
    return out
def line(V, W):
    X, Y = rherm(V), rpos(V); v = [F(V, W, [[X[a][b] + Y[a][b] * z for b in range(V)] for a in range(V)]) for z in range(V + 1)]
    assert all(c.i == 0 for c in v); return interp([c.r for c in v], V)
def quad(V, K, sg=1):
    """g(v,v') = <e_K| G4 exp(v'D) G3 exp(-P(u)) G2 exp(vD) G1 |e_K>: returns g_v g_v' - g g_vv' at 0"""
    one = [Q(1)] * V; u = [rq() for _ in range(V)]; seeds = [R.random() for _ in range(4)]
    def G(i, W): R.seed(seeds[i]); return gates(V, W, 1, sg)
    st = R.getstate(); T = lambda W: sum((W[K][i][i] for i in range(len(W[K]))), C(0)).r
    a = G(0, unit_state(V, K)); b0 = G(1, a); b1 = G(1, pairs(V, a, one, False)); P = lambda W: pairs(V, W, u, True)
    c = lambda W: G(2, W); d = lambda W: T(G(3, W)); rem = lambda W: pairs(V, W, one, False)
    g = d(c(b0)); gv = -d(c(P(b1))); gw = -d(rem(c(P(b0)))); gg = d(rem(c(P(P(b1))))) / 2; R.setstate(st); return gv * gw - g * gg, g
def sector(V, p, q, Au, Ad, dia):
    """matrix of H in the sector (p up, q down); entries (re, im) as Fractions"""
    P, S = subs(V, p), subs(V, q); n = len(P) * len(S); H = [[C(0)] * n for _ in range(n)]
    def one(X, A):
        for k, y in enumerate(X):
            for x in range(V):
                if A[x][y] == 0 or (x != y and x in X): continue
                Z = tuple(sorted(X[:k] + X[k + 1:] + (x,))); yield Z, A[x][y] * (-1) ** (k + Z.index(x))
    iP, iS = {x: i for i, x in enumerate(P)}, {x: i for i, x in enumerate(S)}; m = len(S)
    for i, X in enumerate(P):
        for j, Y in enumerate(S):
            c = i * m + j; H[c][c] = H[c][c] + dia(X, Y)
            for Z, a in one(X, Au): H[iP[Z] * m + j][c] = H[iP[Z] * m + j][c] + a
            for Z, a in one(Y, Ad): H[i * m + iS[Z]][c] = H[i * m + iS[Z]][c] + a
    if any(h.i for r in H for h in r): return [[h.r for h in r] + [-h.i for h in r] for r in H] + [[h.i for h in r] + [h.r for h in r] for r in H]      # real form, every level doubled
    return [[h.r for h in r] for r in H]
def positive(H, lam):
    """exact: is H - lam positive definite? fraction-free elimination in integers"""
    n = len(H); den = 1
    for r in H:
        for h in r: den = den * h.denominator // __import__('math').gcd(den, h.denominator)
    d = lam.denominator * den; M = [[int(H[i][j] * d - (lam * d if i == j else 0)) for j in range(n)] for i in range(n)]; prev = 1
    for k in range(n):
        p = M[k][k]
        if p <= 0: return False
        rk = M[k]
        for i in range(k + 1, n):
            ri = M[i]; f = ri[k]
            for j in range(i, n): ri[j] = (p * ri[j] - f * rk[j]) // prev
            for j in range(k + 1, i): ri[j] = M[j][i]
        for i in range(k + 1, n):
            for j in range(k + 1, i): M[i][j] = M[j][i]
        prev = p
    return True
def solve(A, b):
    n = len(A); A = [r[:] + [c] for r, c in zip(A, b)]
    for k in range(n):
        m = max(range(k, n), key=lambda i: abs(A[i][k])); A[k], A[m] = A[m], A[k]; p = A[k][k] or 1e-300; rk = A[k]
        for i in range(k + 1, n):
            f = A[i][k] / p
            if f:
                ri = A[i]
                for j in range(k, n + 1): ri[j] -= f * rk[j]
    x = [0.0] * n
    for k in range(n - 1, -1, -1): x[k] = (A[k][n] - sum(A[k][j] * x[j] for j in range(k + 1, n))) / (A[k][k] or 1e-300)
    return x
def enclose(H, eps=Q(1, 10 ** 9)):
    """lo < lowest eigenvalue <= hi, both proved: hi by a rational trial vector, lo by exact elimination"""
    n = len(H)
    if n == 1: return H[0][0], H[0][0]
    f = [[float(h) for h in r] for r in H]; s = min(f[i][i] - sum(abs(x) for j, x in enumerate(f[i]) if j != i) for i in range(n)) - .01; g = random.Random(1)
    v = [g.random() + .1 for _ in range(n)]
    for it in range(60):
        v = solve([[f[i][j] - (s if i == j else 0) for j in range(n)] for i in range(n)], v); m = max(map(abs, v)); v = [x / m for x in v]
        if it % 6 == 5:
            nn = sum(x * x for x in v); e = sum(v[i] * f[i][j] * v[j] for i in range(n) for j in range(n)) / nn; res = max(abs(sum(f[i][j] * v[j] for j in range(n)) - e * v[i]) for i in range(n))
            if res < 1e-7: break
            s = e - max(3 * res, 1e-6) if positive(H, Q(e - max(3 * res, 1e-6))) else s
    w = [Q(round(x * 2 ** 40), 2 ** 40) for x in v]; hi = sum(w[i] * sum(H[i][j] * w[j] for j in range(n) if H[i][j]) for i in range(n)) / sum(x * x for x in w)
    lo = Q(round((hi - eps) * 2 ** 44), 2 ** 44)
    if not positive(H, lo): raise SystemExit('no enclosure')
    return lo, hi
def on_site(U, W=None):
    def d(X, Y):
        e = -sum((U[x] for x in X if x in Y), Q(0))
        if W:
            n = [(x in X) + (x in Y) for x in range(len(U))]; e += sum(w * n[x] * n[y] for (x, y), w in W.items())
        return e
    return d
def half(U): return lambda X, Y: sum((U[x] * ((x in X) - Q(1, 2)) * ((x in Y) - Q(1, 2)) for x in range(len(U))), Q(0))
TETRA = [[C(0, s) for s in r] for r in ((0, 1, 1, 1), (-1, 0, 1, -1), (-1, -1, 0, 1), (-1, 1, -1, 0))]
PENTA = [[C([0, 1, -1, -1, 1][(x - y) % 5]) for y in range(5)] for x in range(5)]; PAIR = [[C(0), C(-1)], [C(-1), C(0)]]; STAR = [[C(-1 if (x == 0) != (y == 0) else 0) for y in range(4)] for x in range(4)]
def flux(U, Ms=(1, 2)): return [enclose(sector(4, M, M, TETRA, TETRA, on_site([Q(U)] * 4))) for M in Ms]
def two(U, g): return [enclose(sector(2, M, M, PAIR, PAIR, on_site([Q(U)] * 2, {(0, 1): -Q(g)}))) for M in (1, 2)]
def penta(U): return [enclose(sector(5, p, 5 - p, PENTA, PENTA, half([Q(U)] * 5))) for p in (0, 1, 2)]
def stars(U, w): return [enclose(sector(4, M, M, STAR, STAR, on_site([Q(U)] * 4, {(0, j): Q(w) for j in (1, 2, 3)}))) for M in (1, 2, 3)]
def f6(x): return '%.5f' % (round(float(x), 5) + 0.0)
def mid(e): return (e[0] + e[1]) / 2
def sd(a, b, c): return a[0] + c[0] - 2 * b[1], a[1] + c[1] - 2 * b[0]          # enclosure of a + c - 2b
Z0 = (Q(0), Q(0))
def tab():
    neg = 0
    for U in (1, 2, 3): a, b = flux(U); s = sd(Z0, a, b); neg += s[1] < 0; print('TAB flux U=%d E(0)=0 E(2)=%s E(4)=%s second difference %s' % (U, f6(mid(a)), f6(mid(b)), f6((s[0] + s[1]) / 2)))
    for U, g in ((4, 1), (0, 3), (20, 1)): a, b = two(U, g); s = sd(Z0, a, b); neg += s[1] < 0; print('TAB neighbour U=%d g=%d E(2)=%s E(4)=%s second difference %s' % (U, g, f6(mid(a)), f6(mid(b)), f6((s[0] + s[1]) / 2)))
    for U in (1, 2, 3): a, b, c = penta(U); s = sd(a, b, c); neg += s[1] < 0; print('TAB nonbipartite U=%d e(-5/2)=%s e(-3/2)=%s e(-1/2)=%s second difference %s' % (U, f6(mid(a)), f6(mid(b)), f6(mid(c)), f6((s[0] + s[1]) / 2)))
    for U, w in ((20, 0), (20, 1), (4, 1)): a, b, c = stars(U, w); s = sd(a, b, c); neg += s[1] < 0; print('TAB star U=%d w=%d E(2)=%s E(4)=%s E(6)=%s second difference %s' % (U, w, f6(mid(a)), f6(mid(b)), f6(mid(c)), f6((s[0] + s[1]) / 2)))
    return neg
def refuse(ok, txt):
    if ok: print('REFUSED: ' + txt); sys.exit(3)
    print('no violation found: ' + txt); sys.exit(0)
def control(k):
    if k == 'flux': a, b = flux(2); refuse(sd(Z0, a, b)[1] < 0, 'the same complex hopping for both spins, four sites, U=2: proved E(0)+E(4)-2E(2) < %.6f' % (float(sd(Z0, a, b)[1]) + 1e-6))
    if k == 'neighbour': a, b = two(4, 1); refuse(sd(Z0, a, b)[1] < 0, 'attraction between two neighbours, U=4, g=1: proved E(0)+E(4)-2E(2) < %.6f' % (float(sd(Z0, a, b)[1]) + 1e-6))
    if k == 'nonbipartite': a, b, c = penta(2); refuse(sd(a, b, c)[1] < 0, 'repulsion, five sites, U=2: proved e(-5/2)+e(-1/2)-2e(-3/2) < %.6f' % (float(sd(a, b, c)[1]) + 1e-6))
    if k == 'repulsion':
        n = sum(nonreal(line(3, gates(3, unit_state(3), 2, -1))) > 0 for _ in range(60)); m = sum(quad(3, 1 + i % 2, -1)[0] < 0 for i in range(60)); refuse(n > 0 and m > 0, 'repulsive steps: %d of 60 states have zeros that are not real, the inequality for amplitudes fails in %d of 60 cases' % (n, m))
    print('unknown control'); sys.exit(5)
if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == 'control': control(sys.argv[2])
    bad = []
    def chk(name, ok, txt): print(('ok   ' if ok else 'BAD  ') + name + ': ' + txt); (None if ok else bad.append(name))
    n = 0; ok = True
    for i in range(45):
        V = 2 + i % 2; W = {M: [[C(rq(), rq()) for _ in subs(V, M)] for _ in subs(V, M)] for M in range(V + 1)}; Z = rmat(V); B = rgate(V); Bt = [list(r) for r in zip(*B)]; Bb = [[b.conj() for b in r] for r in B]
        ok &= F(V, hop(V, W, B), Z) == F(V, W, mul(mul(Bt, Z), Bb))
        x = R.randrange(V); al = C(rq(), rq()); k = Q(R.randint(0, 9), 2); w = [[Z[a][b] * (al if a == x else 1) * (al.conj() if b == x else 1) for b in range(V)] for a in range(V)]
        part = {(p, q): F(V, {M: [[W[M][i][j] * int((x in X) == p and (x in Y) == q) for j, Y in enumerate(subs(V, M))] for i, X in enumerate(subs(V, M))] for M in W}, Z) for p in (0, 1) for q in (0, 1)}
        ok &= F(V, W, w) == part[0, 0] + al * part[1, 0] + al.conj() * part[0, 1] + al * al.conj() * part[1, 1] and F(V, att(V, W, x, k), Z) == F(V, W, Z) + part[1, 1] * (k - 1)
        u = rq(); e = [Q(int(j == x)) for j in range(V)]; d = C(1) - Z[x][x] * u
        if d == 0: continue
        Zu = [[Z[a][b] + Z[a][x] * Z[x][b] * u * d.inv() for b in range(V)] for a in range(V)]; ok &= F(V, lin(W, pairs(V, W, e, True), -u), Z) == d * F(V, W, Zu)
        v = C(rq(), rq()); D1 = pairs(V, W, [Q(1)] * V, False); ex = lin(W, D1, v); t = D1; c = v
        for m in range(2, V + 1): t = pairs(V, t, [Q(1)] * V, False); c = c * v * Q(1, m); ex = lin(ex, t, c)
        ok &= F(V, ex, Z) == F(V, W, [[Z[a][b] + (v if a == b else 0) for b in range(V)] for a in range(V)]); n += 1
    chk('formulas of Section 2', ok and n > 35, '%d random states with 2 or 3 sites: hopping, splitting, attraction, adding and removing pairs' % n)
    nz = sum(nonreal(line(V, gates(V, unit_state(V), 1 + i % 3))) for i in range(90) for V in [2 + i % 2]); chk('Theorem 6, zeros', nz == 0, '90 states after random steps, zeros of F(X+zY) counted by Sturm: %d not real' % nz)
    nw = 0
    for i in range(60):
        V = 2 + i % 2; W = unit_state(V)
        for g in [('h', rherm(V)) if j % 2 else ('a', [1 + Q(R.randint(0, 12), 4) for _ in range(V)]) for j in range(4)][::1]: W = hop(V, W, [[g[1][a][b] * Q(1, 3) + 3 * int(a == b) for b in range(V)] for a in range(V)]) if g[0] == 'h' else [W := att(V, W, x, g[1][x]) for x in range(V)][-1]
        c = [sum((W[M][i][i] for i in range(len(W[M]))), C(0)) for M in W]; assert all(z.i == 0 for z in c); c = [z.r for z in c]
        nw += any(c[M] ** 2 * M * (V - M) < (M + 1) * (V - M + 1) * c[M - 1] * c[M + 1] for M in range(1, V)) or nonreal(c) > 0
    chk('inequality (3.4)', nw == 0, '60 products of steps between the unit vectors: %d violations' % nw)
    q = [quad(V, 1 + i % (V - 1)) for i in range(120) for V in [2 + i % 2]]; chk('Theorem 9 at finite times', min(a for a, _ in q) >= 0, '120 cases, all g_v g_v\' - g g_vv\' >= 0, %d with > 0' % sum(a > 0 for a, _ in q))
    limit(); cert = tot = viol = 0
    for i in range(40):
        V = 3 if i % 4 else 4; A = [[C(0)] * V for _ in range(V)]
        for x in range(V):
            A[x][x] = C(R.randint(-2, 2))
            for y in range(x): A[x][y] = C(R.randint(-3, 3), R.randint(-3, 3) if i % 3 == 0 and V == 3 else 0); A[y][x] = A[x][y].conj()
        U = [Q(R.randint(0, 8)) for _ in range(V)]; Ab = [[a.conj() for a in r] for r in A]; E = [enclose(sector(V, M, M, A, Ab, on_site(U))) for M in range(V + 1)]
        for M in range(1, V): s = sd(E[M - 1], E[M], E[M + 1]); tot += 1; cert += s[0] > 0; viol += s[1] < 0
    chk('Theorem 1', viol == 0 and cert > .8 * tot, '40 integer models, energies enclosed to 1e-9: %d second differences, %d proved positive, %d proved negative' % (tot, cert, viol))
    neg = tab(); chk('examples', neg == 11, '%d of 12 second differences in the table proved negative (the star with w=0 is the case of equality)' % neg); limit()
    print('RESULT ' + ('PASS' if not bad else 'FAIL ' + ', '.join(bad))); sys.exit(1 if bad else 0)

"""Program 1 (ball arithmetic, python-flint, 128 bits). usage: prog1.py [J] [formula] [formula:q:w] [certificate files ...]
J        : encloses the lattice Green function J(0), J(110), J(111)
formula  : the closed formula for q = 18,...,24 (Table 1) and all q >= 25;  formula:q:w tests one pair (q, w)
file     : checks inequality (5.1) for every interval of a certificate
Exit code 0: everything verified; 1: something refused; 2: wrong input."""
import sys, itertools, time
from fractions import Fraction as Fr
from flint import arb, acb, ctx, fmpq
ctx.prec = 128
A = lambda f: arb(fmpq(Fr(f).numerator, Fr(f).denominator))
HALF, QUARTER = Fr(1, 2), Fr(1, 4)

# ---- J(x) = int_0^oo prod_i e^{-2t} I_{x_i}(2t) dt, with t = e^u -------------------------------------------------------
def green(n, lo=-45, hi=44):
    """[0, e^lo] contributes at most e^lo; the tail beyond e^hi is at most 2 (pi/16)^(3/2) e^(-hi/2), as e^{-y}I_n(y) <= sqrt(pi/(8y))"""
    def f(u, _):
        t = u.exp(); z = t
        for k in n: z = z * (2*t).bessel_i(k, scaled=True)
        return z
    s = arb(0)
    for k in range(lo, hi): s += acb.integral(f, k, k+1, rel_tol=arb(2)**-60, abs_tol=arb(2)**-60).real
    r = 2*(arb.pi()/16)**(arb(3)/2)*(-arb(hi)/2).exp() + arb(lo).exp()
    return s + r/2 + arb(0, 1)*(r/2)
J0 = green((0, 0, 0)); J = [J0, J0 - arb(1)/6, green((1, 1, 0)), green((1, 1, 1))]
def show_J():
    g = lambda k: arb.gamma(arb(k)/24)
    w = arb(6).sqrt()/(32*arb.pi()**3)*g(1)*g(5)*g(7)*g(11)/6; g0 = 2*w; p2 = arb.pi()**2          # known closed forms, comparison only
    cf = [w, (5*g0/12 - 1/(2*p2*g0))/2, (-g0/8 + 3/(4*p2*g0))/2]
    ok = all(a.overlaps(b) for a, b in zip(cf, (J[0], J[2], J[3])))
    print('J(0) =', J[0].str(9), ' J(110) =', J[2].str(8), ' J(111) =', J[3].str(8), ' known closed forms inside:', ok); return ok
# ---- closed formula ----------------------------------------------------------------------------------------------------
TABLE = {18: '1.4222', 19: '1.4344', 20: '1.4458', 21: '1.4566', 22: '1.4669', 23: '1.4768', 24: '1.4862'}
def formula(q, w, all_larger=False, least=None):
    w = A(Fr(w)); K = arb(3)/2*J0/w*(1 if all_larger else arb(q-1)/(q+w)); T = (1+w)**3/(q*(1+w/q)**3)
    ok = bool(K < A(QUARTER)); d = (A(QUARTER)-K).sqrt() if ok else arb(0); ok &= bool(T < A(HALF)+d)
    if least: ok &= bool(2*d > A(Fr(least)))     # the jump in the theorem
    print('formula q %s %d  w = %s  K = %s  1/2+delta = %s  T = %s  jump of theta >= %s : %s'
          % ('>=' if all_larger else '=', q, w.str(5, radius=False), K.str(6, radius=False), (A(HALF)+d).str(6, radius=False), T.str(6, radius=False), '%.4f' % (int(float((2*d).lower())*10**4)/10**4), 'VERIFIED' if ok else 'REFUSED (inequality fails)')); return ok
# ---- the cube -----------------------------------------------------------------------------------------------------------
V = list(itertools.product((0, 1), repeat=3)); D = [[sum(abs(a-b) for a, b in zip(x, y)) for y in V] for x in V]
E = [(i, j) for i in range(8) for j in range(i) if D[i][j] == 1]; assert len(E) == 12
def clusters(n):
    """Z of the first n corners = sum over edge sets of w^edges q^clusters: returns {(edges, clusters): number}"""
    ed = [e for e in E if max(e) < n]; N = {}
    for m in range(1 << len(ed)):
        p = list(range(n)); c = n
        for b, (i, j) in enumerate(ed):
            if m >> b & 1:
                while p[i] != i: i = p[i]
                while p[j] != j: j = p[j]
                if i != j: p[i] = j; c -= 1
        k = (bin(m).count('1'), c); N[k] = N.get(k, 0)+1
    return N
N8, N7 = clusters(8), clusters(7); Z = lambda N, q, w: sum(c*w**e*q**k for (e, k), c in N.items())
def norm(c):                                   # colour 1 is written 0, the other colours are numbered in order of appearance
    m = {0: 0}; return tuple(m.setdefault(a, len(m)) for a in c)
P = [()]
for _ in range(8): P = [p+(k,) for p in P for k in range(max((0,)+p)+2)]
SYM = [[V.index(tuple(v[pm[k]] ^ fl[k] for k in range(3))) for v in V] for pm in itertools.permutations(range(3)) for fl in V]
ROWS = []                                      # e_0..e_3 of (1,..,1,-1,..,-1) with m minus signs
for m in range(4):
    s = [1]*(3-m)+[-1]*m; ROWS.append((1, sum(s), s[0]*s[1]+s[1]*s[2]+s[0]*s[2], s[0]*s[1]*s[2]))
def averages(p):
    e = sum(p[i] == p[j] for i, j in E); mix = sum((p[i] == 0) != (p[j] == 0) for i, j in E); same = sum(p[i] == p[j] != 0 for i, j in E)
    G = [Fr(sum(p[i] == 0 == p[j] for i in range(8) for j in range(8) if D[i][j] == r), {1: 24, 2: 24, 3: 8}[r]) for r in (1, 2, 3)]
    return A(Fr(e, 12)), A(Fr(p.count(0), 8)), [A(x) for x in G], A(Fr(mix, 12)), A(Fr(same, 12)), A(Fr(12-e-mix, 12))
def certificate(fn):
    T0 = time.time(); L = open(fn).read().split('\n'); h = L[0].split(); q, t, R = int(h[1]), Fr(h[3]), int(h[5]); why = set()
    reps = [tuple(map(int, s)) for s in L[1].split()]; name = 'program 1  q = %d  level %s' % (q, t)
    if len(L) < 2+2*R or not all(len(L[2+2*r].split()) == 7 and len(L[3+2*r].split()) == len(reps) for r in range(R)):
        print('RESULT %s : REFUSED (format)' % name); return False
    orb, im = {}, []
    for k, r in enumerate(reps):
        I = [norm([r[g[i]] for i in range(8)]) for g in SYM]; im.append(I)
        for z in I: assert orb.setdefault(z, k) == k
    assert len(orb) == len(P)                  # every colouring of the cube belongs to exactly one listed orbit
    F = [averages(r) for r in reps]; ta = A(t); pre = [p for p in {p[:7]: 0 for p in P} if max(p) <= q-1]
    def kids(s):
        m = max(s); K = [(s+(k,), 1) for k in range(m+1)]
        return K+[(s+(m+1,), q-1-m)] if q-1-m > 0 else K
    end, worst, w0 = Fr(0), None, -arb(q)/2+(arb(q)*q/4+6*J0*(q-1)).sqrt()
    for r in range(R):
        v = L[2+2*r].split(); a, b = Fr(v[0]), Fr(v[1]); xs = [Fr(z) for z in v[2:]]; x = [A(z) for z in xs]; y = [A(Fr(z)) for z in L[3+2*r].split()]
        if a != end or b <= a: why.add('gap between intervals')
        if min(xs[1:]) < 0: why.add('negative multiplier')
        if a == 0 and any(xs[1:]): why.add('multiplier at w = 0')
        end = b; ey = [z.exp() for z in y]; ln7 = {s: sum((n*ey[orb[c]] for c, n in kids(s)), arb(0)).log() for s in pre}
        aa = A(a); lb = (1+A(b)).log(); k1 = (aa+q-1)/(aa*(aa+q)) if a > 0 else None; U = []
        for k, (e, th, G, mix, same, dif) in enumerate(F):
            if max(reps[k]) > q-1: U.append(None); continue
            z = 3*lb*e + x[0]*(th-ta)
            if a > 0:
                C = G[0]*(k1*(1+aa)-1) + mix*k1*(1+aa) + same*k1/(1+aa) + dif*k1
                for m in range(4):
                    z += x[1+m]*(sum(c*j for c, j in zip(ROWS[m], J))*C - th - sum(ROWS[m][i+1]*G[i] for i in range(3)) + sum(ROWS[m])*ta*ta)
            U.append(z + sum((ln7[c[:7]] for c in im[k]), arb(0))/48)
        up = None
        for s in pre:
            z = sum((n*U[orb[c]].exp() for c, n in kids(s)), arb(0)).log()-ln7[s]; up = z if up is None else up.max(z)
        wq = fmpq(a.numerator, a.denominator); gap = (arb(Z(N8, q, wq))/arb(Z(N7, q, wq))).log()-up; worst = gap if worst is None else worst.min(gap)
        if not gap > 0: why.add('inequality fails')
    if not A(end) > w0: why.add('does not reach w0')
    print('RESULT %s  %d intervals  0 <= w <= %.7f  w0 = %s  smallest slack %s : %s (%.0f s)' % (name, R, float(end), w0.str(7, radius=False), worst.str(5), 'REFUSED ('+', '.join(sorted(why))+')' if why else 'VERIFIED', time.time()-T0))
    sys.stdout.flush(); return not why
if __name__ == '__main__':
    good = True
    for arg in sys.argv[1:]:
        if arg == 'J': good &= show_J()
        elif arg == 'formula':
            for q in TABLE: good &= formula(q, TABLE[q], least='0.258')
            good &= formula(25, '1.63', True, least='0.258')
        elif arg.startswith('formula:'): good &= formula(int(arg.split(':')[1]), arg.split(':')[2])
        else: good &= certificate(arg)
    print('PROGRAM 1:', 'ALL VERIFIED' if good else 'REFUSED'); sys.exit(0 if good else 1)

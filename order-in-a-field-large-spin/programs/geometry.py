# geometry.py: three facts about grids that the programs conditions.py and conditions_2.c use, certified in exact integer arithmetic.
#  (1) the resistance numbers r_T of the start (S1), Section 6.1: r_T^2 |T| = max over c in T of sum_{c' in T} Phi(c,c'),
#      Phi(c,c') = <nu_c, L^{-1} nu_c'> on a free cube of N^3 cells, N = 64 (case R) or 128 (case S), L = sum over joined pairs of |x_c-x_c'|^2,
#      nu_c = uniform law on the 26 (case R) or 6 (case S) cells joined to c;
#  (2) Phi(c,c') > 0 for all c, c' in the largest block T; (3) the weight 17 of Lemma 5.2 for r = 1.
# Method: a potential x is found in floating point and rounded to integers y = N_b 2^e x. The residual N_b 2^e nu - L y is then computed WITHOUT error
# in 64-bit integers (all numbers stay below 2^62), and |<nu_c, L^{-1} res>| <= |nu_c| (N^2/8) |res|, because L >= 4 sin(pi/2N)^2 >= 8/N^2 on mean zero.
# Rounding errors of the floating solution only make the residual larger; they cannot make a wrong bound pass.
# usage: python3 -I geometry.py          about half a minute, one thread
#        python3 -I geometry.py control  numbers lowered by 0.00001 and the weight 16: must be refused
import sys, itertools, math
from fractions import Fraction as Fr
import numpy as np
R_R = ['0.077156', '0.071792', '0.068009', '0.063154', '0.059011', '0.054370', '0.050510', '0.046976']
R_S = ['0.290349', '0.265355', '0.250389', '0.238740', '0.234729', '0.231135', '0.227639', '0.217162', '0.207738', '0.199261']

class Grid:
    """free cube of N^3 cells; everything is done layer by layer, so that few arrays are in memory at the same time"""
    def __init__(g, case):
        g.case = case; g.N = N = 64 if case == 'R' else 128; g.Nb = 26 if case == 'R' else 6; g.e = 48 if case == 'R' else 52
        j = np.arange(N); g.C = np.cos(np.pi*np.outer(j, j+0.5)/N)*math.sqrt(2/N); g.C[0] /= math.sqrt(2); g.c1 = np.cos(np.pi*j/N)      # orthogonal cosine transform
    def symbol(g, i):                                          # layer i of the symbol of L with reflecting ends (exact for case S, a preconditioner for case R)
        c = g.c1
        if g.case == 'S': q = 2*(3-c[i]-c[:, None]-c[None, :])
        else: l = (1+2*c)/3; q = 27*(1-l[i]*l[:, None]*l[None, :])
        if i == 0: q[0, 0] = 1
        return q
    def transform(g, x, C):                                    # in place
        for i in range(g.N): x[i] = C@x[i]@C.T
        for i in range(g.N): x[:, i, :] = C@x[:, i, :]
    def prec(g, x):                                            # in place: x -> (reflecting L)^{-1} x on mean zero
        g.transform(x, g.C)
        for i in range(g.N): x[i] /= g.symbol(i)
        x[0, 0, 0] = 0; g.transform(x, g.C.T); return x
    def adj(g, a, i):                                          # layer i of the sum over the joined cells, without wrapping
        near = [a[k] for k in (i-1, i+1) if 0 <= k < g.N]; c = a[i]
        if g.case == 'S':
            b = near[0].copy()
            for q in near[1:]: b += q
            b[1:] += c[:-1]; b[:-1] += c[1:]; b[:, 1:] += c[:, :-1]; b[:, :-1] += c[:, 1:]; return b
        t = c.copy()
        for q in near: t += q
        u = t.copy(); u[1:] += t[:-1]; u[:-1] += t[1:]; b = u.copy(); b[:, 1:] += u[:, :-1]; b[:, :-1] += u[:, 1:]; return b-c
    def degree(g, i):
        o = np.ones(g.N, dtype=np.int64); o[0] = o[-1] = 0
        if g.case == 'S': f = lambda t: 1+t; return f(int(o[i]))+f(o)[:, None]+f(o)[None, :]
        return (2+int(o[i]))*(2+o)[:, None]*(2+o)[None, :]-1
    def lap(g, a, i): return g.degree(i)*a[i]-g.adj(a, i)
    def solve(g, ind):                                         # ind: 0/1 array of cells; returns y (integers) and a bound of the norm of the residual in units of x
        N = g.N; T = int(ind.sum()); rhs = lambda i: g.adj(ind, i)/g.Nb-T/N**3; x = np.zeros((N,)*3)
        if g.case == 'S':
            for i in range(N): x[i] = rhs(i)
            g.prec(x)
        else:                                                  # conjugate gradients
            r = np.array([rhs(i) for i in range(N)]); z = g.prec(r.copy()); p = z.copy(); rz = (r*z).sum()
            for it in range(100):
                w = np.array([g.lap(p, i) for i in range(N)]); al = rz/(p*w).sum(); x += al*p; r -= al*w
                if (r*r).sum() < 1e-30: break
                z = g.prec(r.copy()); n = (r*z).sum(); p = z+n/rz*p; rz = n
        x *= g.Nb*2.0**g.e; np.rint(x, out=x); assert max(x.max(), -x.min()) < 2.0**62/(2*g.Nb+2); y = x.view(np.int64)
        for i in range(N): y[i] = x[i].astype(np.int64)        # the same memory, now as integers
        c = T*g.Nb*(2**g.e//N**3); tot = 0; norm2 = 0          # c is exact: N^3 divides 2^e
        for i in range(N):
            q = (g.adj(ind, i).astype(np.int64) << g.e)-c-g.lap(y, i); assert int(np.abs(q).max()) < 2**24; tot += int(q.sum()); norm2 += int((q*q).sum())
        assert tot == 0; return y, Fr(math.isqrt(norm2)+1, g.Nb*2**g.e)
    def values(g, ind, box):                                   # <nu_c, L^{-1} nu_ind> for c in the box, with the error bound; |nu_c - mean| <= Nb^(-1/2) <= 1
        y, rs = g.solve(ind); m = Fr(sum((int((y[i] >> 26).sum()) << 26)+int((y[i] & (2**26-1)).sum()) for i in range(g.N)), g.N**3)
        v = [int(q) for i in range(box[0].start, box[0].stop) for q in g.adj(y, i)[box[1:]].ravel()]
        return [(Fr(a, g.Nb)-m)/(g.Nb*2**g.e) for a in v], Fr(g.N**2, 8)*rs

def shapes(case): return [(1, 1, 1)]+[(r, r+1, r+1) for r in range(1, 8)] if case == 'R' else [(1+(q+2)//3, 1+(q+1)//3, 1+q//3) for q in range(10)]
def resistance(case, claimed):
    g = Grid(case); N, values = g.N, g.values; ok = True
    for sh, d in zip(shapes(case), claimed):
        o = [N//2-s//2 for s in sh]; box = tuple(slice(o[i], o[i]+sh[i]) for i in range(3)); a = np.zeros((N,)*3, dtype=np.int8); a[box] = 1
        v, err = values(a, box); T = math.prod(sh); top = max(v)+err; good = Fr(d)**2*T >= top; ok = ok and good
        print('case %s block %dx%dx%d: r_T = %.7f, error of r_T^2 |T| at most %.1e, bound %s %s' % ((case,)+sh+(math.sqrt(max(v)/T), float(err), d, 'holds' if good else 'REFUSED')), flush=True)
    return ok
def positive(case):
    g = Grid(case); N, values = g.N, g.values; sh = shapes(case)[-1]; o = [N//2-s//2 for s in sh]; box = tuple(slice(o[i], o[i]+sh[i]) for i in range(3)); seen = set(); low = None
    for c in itertools.product(*[range(s) for s in sh]):       # reflections and exchanges of coordinates that map block and cube to themselves
        at = [c[i]+o[i] for i in range(3)]; key = [min(at[i], N-1-at[i]) if 2*o[i]+sh[i] == N else at[i] for i in range(3)]
        key = (key[0],)+tuple(sorted(key[1:])) if case == 'R' else tuple(sorted(key))
        if key in seen: continue
        seen.add(key); a = np.zeros((N,)*3, dtype=np.int8); a[tuple(at)] = 1; v, err = values(a, box); low = min(v)-err if low is None else min(low, min(v)-err)
    print('case %s: Phi(c,c\') >= %.6f for all c, c\' in the block %dx%dx%d (%d solutions)' % ((case, float(low)-1e-9)+sh+(len(seen),)), flush=True); return low > 0
def weight():
    """largest total weight with which a pair {a,b} of touching cells is used by the face pairs {c,c+e}, over all choices of g(c) in c+{0}x{0,1}^2 and of the detour h"""
    use = {}; dist = lambda a, b: max(abs(x-y) for x, y in zip(a, b)); off = [(0, s, t) for s in (0, 1) for t in (0, 1)]
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        w = {}
        for a in off:
            for o in off:
                b = tuple(x+y for x, y in zip(e, o))
                if a == b: continue
                if dist(a, b) == 1: w[frozenset((a, b))] = max(w.get(frozenset((a, b)), 0), 1)
                else:
                    assert dist(a, b) == 2
                    for q in itertools.product(range(-2, 4), repeat=3):
                        if dist(q, a) == 1 == dist(q, b): w[frozenset((q, a))] = w[frozenset((q, b))] = 2
        for k, val in w.items(): x, y = sorted(k); d = tuple(q-p for p, q in zip(x, y)); use[d] = use.get(d, 0)+val       # sum over the translates of c
    return max(use.values())

if __name__ == '__main__':
    control = len(sys.argv) > 1 and sys.argv[1] == 'control'
    low = lambda l: ['%.6f' % (float(x)-1e-5) for x in l]
    if control:
        a = resistance('R', low(R_R)[:3]); b = resistance('S', low(R_S)[:3]); w = weight() <= 16; print('weight at most 16:', 'holds' if w else 'REFUSED')
        print('RESULT CONTROLS REFUSED' if not (a or b or w) else 'RESULT CONTROL ACCEPTED (BAD)')
    else:
        w = weight(); print('largest weight of a pair of touching cells:', w)
        ok = [w <= 17, resistance('R', R_R), positive('R'), resistance('S', R_S), positive('S')]; print('RESULT PASS' if all(ok) else 'RESULT FAIL')

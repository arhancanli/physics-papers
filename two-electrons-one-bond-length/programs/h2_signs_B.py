# second program for the last step: signs of F and one minimum, decimal interval arithmetic (outward rounding, 40 digits), every condition tested on small cells of R
import sys, json; from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING, localcontext
getcontext().prec = 40; tiny = D('1e-30')
P = sorted((D(d['n'])/64, D(repr(d['L']))-D('2e-6'), D(repr(d['U']))+D('1e-9')) for d in map(json.loads, open(sys.argv[1])) if d['levels']); Q = sorted((D(d['n'])/64, D(repr(d['z2']))) for d in map(json.loads, open(sys.argv[2])) if d['ok'])
r = [D(0)]+[p[0] for p in P]; gl = [D(0)]+[p[0]**2*p[1]-tiny for p in P]; gu = [D(0)]+[p[0]**2*p[2]+tiny for p in P]; n = len(r)
quot = [(r[i], r[j], (gl[j]-gu[i])/(r[j]-r[i])-tiny, (gu[j]-gl[i])/(r[j]-r[i])+tiny) for i in range(n) for j in range(i+1, min(i+9, n))]
def slope(a, b):                     # g' on [a,b]: g decreasing slope (concave): lower from quotients to the right of b, upper from quotients to the left of a
    lo = [q[2] for q in quot if q[0] >= b]; hi = [q[3] for q in quot if q[1] <= a]; return (max(lo) if lo else None), (min(hi) if hi else None)
def value(x):                        # enclosure of g(x): chord below, tangents above
    k = max(i for i in range(n) if r[i] <= x); 
    if k == n-1: return gl[k], gu[k]
    low = gl[k]+(gl[k+1]-gl[k])*(x-r[k])/(r[k+1]-r[k])-tiny; lo, _ = slope(r[k+1], r[k+1]); _, hi = slope(r[k], r[k]); c = []
    if hi is not None: c.append(gu[k]+hi*(x-r[k]))
    if lo is not None: c.append(gu[k+1]-lo*(r[k+1]-x))
    return low, min(c)+tiny
CELL = D(1)/512
def cells(a, b):
    x = a
    while x < b: yield x, min(x+CELL, b); x += CELL
def F(a, b):                         # enclosure of F = R g' - 2g on the cell; g is decreasing for R > .4? not used: both ends and concavity
    lo, hi = slope(a, b); va, vb = value(a), value(b); gmin = min(va[0], vb[0]); gmax = max(va[1]+max(hi, D(0))*(b-a), vb[1]+max(-lo, D(0))*(b-a)) if lo is not None and hi is not None else None
    up = max(a*hi, b*hi)-2*gmin if hi is not None else None; dn = min(a*lo, b*lo)-2*gmax if lo is not None and gmax is not None else None
    return dn, up
start = max(p[0] for p in P if p[0]*abs(p[1]-1/p[0]) < 1); A = start; stop = None
for a, b in cells(start, r[-2]):
    u = F(a, b)[1]
    if u is not None and u < 0: A = b
    else: break
B = r[-2]
for a, b in reversed(list(cells(A, r[-2]))):
    d = F(a, b)[0]
    if d is not None and d > 0: B = a
    else: break
def second(x):                       # chord of the lower bounds of g1+g2
    for (a, z), (b, w) in zip(Q, Q[1:]):
        if a <= x <= b:
            la, lb = (next(gl[i] for i in range(n) if r[i] == t) for t in (a, b)); return ((la+a*a*z)*(b-x)+(lb+b*b*w)*(x-a))/(b-a)-tiny
def theta(a, b):                     # 3 kappa on [a,b]
    t = D(0)
    for c, d in cells(a, b):
        lo, hi = slope(c, d); (l1, u1), (l2, u2) = value(c), value(d); up_g = max(u1, u2)-lo*(d-c)*0+abs(lo)*(d-c); low_g = min(l1, l2); gam = min(second(c), second(d))-2*up_g
        assert gam > 0; T0u = up_g-min(c*lo, d*lo); T0l = low_g-max(c*hi, d*hi); k1 = (1+T0u/gam)/c; mu = D('0.62'); e = up_g-c; ee = min(value(c/mu)[0]-c/mu, value(d/mu)[0]-d/mu)
        k2 = (mu/(1-mu)+max(D(0), (e-mu*ee)/(1-mu)-T0l)/gam)/c; t = max(t, 3*max(k1, k2))
    return t
def absmean(p, c, d, x):             # int hat |s-x|, exact
    h = 2/(d-p); m = (p+c+d)/3
    return (m-x+h*(x-p)**3/(3*(c-p)) if x <= c else x-m+h*(d-x)**3/(3*(d-c)))+tiny
TH = {}; ok = True; worst = None
for a, b in cells(A, B):
    need = -slope(a, b)[1]/b; best = None
    for i in range(1, n):
        for j in range(i+1, min(i+5, n)):
            for k in range(j+1, min(j+5, n)):
                if not (r[i] <= a and b <= r[k] and r[k]-r[i] <= D('.2') and r[i] >= Q[0][0] and r[k] <= Q[-1][0]): continue
                M = 2*((gu[j]-gl[i])/(r[j]-r[i])-(gl[k]-gu[j])/(r[k]-r[j]))/(r[k]-r[i])
                if (i, k) not in TH: TH[(i, k)] = theta(r[i], r[k])
                v = M*(TH[(i, k)]*max(absmean(r[i], r[j], r[k], a), absmean(r[i], r[j], r[k], b))).exp()+tiny; best = v if best is None else min(best, v)
    good = best is not None and best < need; ok = ok and good
    if best is not None: worst = need-best if worst is None else min(worst, need-best)
E = [(value(x)[0]/x**2) for x, _ in cells(A, B)]; low = min((min(value(a)[0], value(b)[0]))/a**2 for a, b in cells(A, B)); Um = min(p[2] for p in P)
print("RESULT B signs: E' < 0 on (0, %.6f], E' > 0 on [%.6f, %.6f], F' > 0 between %s, worst margin %.3f ; %.6f <= D <= %.6f %s" % (A, B, r[-2], ok, worst if worst is not None else -9, -1-Um, -1-low, 'OK' if ok else 'FAIL'))

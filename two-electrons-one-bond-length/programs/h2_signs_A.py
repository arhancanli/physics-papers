# exact rational arithmetic: from certified L <= E(R) <= U at grid points (levels certificate true) to the signs of E' and to one minimum.
# g = R^2 E concave, g(0) = 0; F = R^3 E' = R g' - 2 g; F' = R g'' - g'
import sys, json, math
from fractions import Fraction as Fr
f = lambda x: float(x)
pts = {}                                                                          # slack 1e-9 (U) and 2e-6 (L): the values checked by both programs
for l in open(sys.argv[1]):
    d = json.loads(l)
    if d['levels'] and d['L'] is not None:
        r = Fr(d['n'], 64); u, w = Fr(d['U'])+Fr(1, 10**9), Fr(d['L'])-Fr(2, 10**6); o = pts.get(r); pts[r] = (max(w, o[0]), min(u, o[1])) if o else (w, u)
R = [Fr(0)]+sorted(pts); GL = [Fr(0)]+[r*r*pts[r][0] for r in R[1:]]; GU = [Fr(0)]+[r*r*pts[r][1] for r in R[1:]]; n = len(R)
sup = [None]*n; slo = [None]*n                                                     # sup[k] >= g'(R) for R >= R_k ; slo[k] <= g'(R) for R <= R_k
for k in range(1, n): sup[k] = min((GU[j]-GL[i])/(R[j]-R[i]) for j in range(1, k+1) for i in range(j))
for k in range(1, n-1): slo[k] = max((GL[j]-GU[i])/(R[j]-R[i]) for i in range(k, n-1) for j in range(i+1, n))
r1 = max(r for r in R[1:] if r*abs(pts[r][0]-1/r) < 1); first = r1*abs(pts[r1][0]-1/r1); print('R1 = %.6f, R1 |E_el(R1)| <= %.5f %s' % (f(r1), f(first), 'OK' if first < 1 else 'FAIL'))
neg, pos = [], []
for k in range(1, n-1):
    a, b = R[k], R[k+1]
    v = max(a*sup[k]-2*GL[k], b*sup[k]-2*GL[k+1]); neg.append((a, b, v < 0, v))      # F <= R sup - 2 chord
    if slo[k+1] is not None:
        s = slo[k+1]; w1 = min(x*s-2*(GU[k+1]-s*(b-x)) for x in (a, b)); w2 = min(x*s-2*(GU[k]+sup[k]*(x-a)) for x in (a, b)); w = max(w1, w2); pos.append((a, b, w > 0, w))
A = r1
for a, b, ok, v in neg:
    if ok and a == A: A = b
B = None; last = None
for a, b, ok, w in reversed(pos):
    if ok and (B is None or b == B): last = last or b; B = a
    elif B is not None: break
print("E' < 0 on (0, %.6f] %s ; E' > 0 on [%.6f, %.6f] (grid of %d points)" % (f(A), 'OK' if first < 1 else 'FAIL', f(B) if B else -1, f(last) if last else -1, n-1))
print('smallest margins of F: negative side %.4f, positive side %.4f' % (f(min([-v for a, b, ok, v in neg if ok and a >= r1 and b <= A] or [0])), f(min([w for a, b, ok, w in pos if ok and B is not None and a >= B] or [0]))))
best = min(R[1:], key=lambda r: pts[r][1]); Um = pts[best][1]
print('smallest upper bound: E(%.6f) <= %.9f ; binding energy D >= %.6f' % (f(best), f(Um), f(-1-Um)))
if len(sys.argv) > 2 and B is not None:
    sec = {Fr(d['n'], 64): Fr(d['z2']) for d in map(json.loads, open(sys.argv[2])) if d['ok']}; S = sorted(sec); assert all(s in pts for s in S)
    sumL = lambda x: next((r2-x)/(r2-r1_)*r1_*r1_*(pts[r1_][0]+sec[r1_])+(x-r1_)/(r2-r1_)*r2*r2*(pts[r2][0]+sec[r2]) for r1_, r2 in zip(S, S[1:]) if r1_ <= x <= r2)
    idx = {r: i for i, r in enumerate(R)}
    def gup(x):                                                                       # upper bound of g(x): tangents from both sides
        k = max(i for i in range(1, n) if R[i] <= x); c = [GU[k]+sup[k]*(x-R[k])]
        if k+1 < n and slo[k+1] is not None: c.append(GU[k+1]-slo[k+1]*(R[k+1]-x))
        return min(c)
    def glo(x):
        k = max(i for i in range(0, n-1) if R[i] <= x); return ((R[k+1]-x)*GL[k]+(x-R[k])*GL[k+1])/(R[k+1]-R[k])
    MU = Fr(3, 5)
    def kappa(k):
        """upper bound of |V-v0| <= kappa K for all R in [R_k, R_k+1]"""
        a, b = R[k], R[k+1]; gam = min(sumL(a)-2*GU[k], sumL(b)-2*GU[k+1], *(sumL(a+(b-a)*Fr(j, 4))-2*gup(a+(b-a)*Fr(j, 4)) for j in range(5)))
        # gamma(R) >= concave chord - 2 g_up: on each quarter use linear pieces of g_up: checked at quarter points minus the Lipschitz slack below
        assert 2*(sup[k]-slo[k+1]) <= abs(sup[k])+abs(slo[k+1])                    # then the slack below is at least (b-a)/4*(sup-slo)/2
        slack = (b-a)/4*(abs(sup[k])+abs(slo[k+1]))*2/8; gam -= slack
        T0 = max(GU[k], GU[k+1])-b*slo[k+1] if slo[k+1] < 0 else None                  # T0 = g - R g' <= max g_up - R slo  (slo < 0)
        T0 = max(T0, *(gup(a+(b-a)*Fr(j, 4))-b*slo[k+1] for j in range(5)))+slack
        kp = (1+T0/gam)/a
        # lower side: T <= [K + e - mu e(R/mu)]/(1-mu), e = g - R
        ee = max(gup(a+(b-a)*Fr(j, 4)) for j in range(5))+slack-a; em = min(glo(a/MU)-a/MU, glo(b/MU)-b/MU); T0lo = min(GL[k], GL[k+1])-a*sup[k]  # T0 >= g_lo - R sup (sup<0)
        km = (1/(1-MU)-1+max(Fr(0), (ee-MU*em)/(1-MU)-T0lo)/gam)/a
        return max(kp, km), gam
    KP = {}
    for k in range(1, n-1):
        if S[0] <= R[k] and R[k+1] <= S[-1]: KP[k] = kappa(k)
    def expup(x): return Fr(math.exp(f(x))*(1+1e-12))
    ok_all, worst, k0, k1 = True, None, idx[A]-1, idx[B]+1
    for k in range(k0, k1):
        a, b = R[k], R[k+1]; need = -sup[k]/b; bestB = None                            # -g'(R)/R >= -sup/b
        for i in range(k-4, k+3):
            for q in range(i+1, i+5):
                for j in range(q+1, q+5):
                    if i < 1 or j >= n or not all(m in KP for m in range(i, j)) or not (R[i] <= a and b <= R[j]): continue
                    p, c, d = R[i], R[q], R[j]; M = -2*((GL[j]-GU[q])/(d-c)-(GU[q]-GL[i])/(c-p))/(d-p); th = 3*max(KP[m][0] for m in range(i, j))
                    def m1(x):                                                          # int hat(s)|s-x| ds, hat on [p,c,d] with integral 1
                        h = Fr(2)/(d-p); mean = (p+c+d)/3
                        if x <= c: return mean-x+2*(h*(x-p)**3/(6*(c-p)))
                        return x-mean+2*(h*(d-x)**3/(6*(d-c)))
                    Bd = M*expup(th*max(m1(a), m1(b))); bestB = Bd if bestB is None else min(bestB, Bd)
        good = bestB is not None and bestB < need; ok_all = ok_all and good; marg = need-bestB if bestB is not None else None
        if marg is not None: worst = marg if worst is None else min(worst, marg)
        print("  [%.4f,%.4f] -g'' <= %s need < %.4f kappa %.2f gamma %.3f %s" % (f(a), f(b), '%.4f' % f(bestB) if bestB is not None else None, f(need), f(KP[k][0]) if k in KP else -1, f(KP[k][1]) if k in KP else -1, 'ok' if good else 'NO'))
    # binding energy: lower bound of E on [A,B] from chords: E >= (c0 + c1 R)/R^2, whose only stationary point is R = -2 c0/c1: exact minimum over the interval
    def chordmin(k):
        c1 = (GL[k+1]-GL[k])/(R[k+1]-R[k]); c0 = GL[k]-c1*R[k]; T = [R[k], R[k+1]]+([-2*c0/c1] if c1 != 0 and R[k] < -2*c0/c1 < R[k+1] else []); return min((c0+c1*t)/t**2 for t in T)
    lowE = min(chordmin(k) for k in range(k0, k1)); print('binding energy: %.9f <= D <= %.9f (exact minimum of the chords)' % (f(-1-Um), f(-1-lowE)))
    print('RESULT H2 (0, %.4f]: %s ; one critical point, a minimum, in (%.6f, %.6f); worst margin %s ; %.6f <= D <= %.6f' % (f(last), 'OK' if ok_all and first < 1 else 'FAIL', f(A), f(B), '%.3f' % f(worst) if worst is not None else None, f(-1-Um), f(-1-lowE)))

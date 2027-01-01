# Third evaluation of the chain of inequalities of the paper (units J_b = 2), no code shared with chain_a.py or chain_b.py.
# Ball arithmetic (python-flint); only the tail of the series in integrals() is an estimate. Prints all rows of Table 1 and the margins.
import sys, resource, numpy as np
from fractions import Fraction as Fr
from flint import arb, ctx, fmpq
ctx.prec = 160
def A(x): return arb(fmpq(x.numerator, x.denominator)) if isinstance(x, Fr) else arb(x)
def F(s): return A(Fr(s))
def up(x): return arb(x.upper())
def lo(x): return arb(x.lower())
def hull(a, b): return A((a+b)/2) + arb(0, 1)*A((b-a)/2)
V = [Fr(s) for s in ".3505 1.003 .1011 -.5933 .9939 -.2088 -.7541 .4746 -.0156".split()]
V1, Vn = A(sum(V)), A(sum(abs(v) for v in V))
def check_V():                                   # V >= max(0,.35+x), centred form, adaptive
    dV = [k*V[k] for k in range(1, 9)]
    def ev(c, x):
        s = arb(0)
        for a in reversed(c): s = s*x + A(a)
        return s
    for sub in (None, Fr("0.35")):
        c = list(V)
        if sub is not None: c[0] -= sub; c[1] -= 1
        d = [k*c[k] for k in range(1, 9)]; st = [(Fr(-1), Fr(1))]; n = 0
        while st:
            a, b = st.pop(); n += 1; X = hull(a, b); m = (a+b)/2
            if lo(ev(c, A(m)) + ev(d, X)*(X-A(m))) >= 0: continue
            if b-a < Fr(1, 10**6): return False, (float(a), float(ev(c, A(m))))
            st += [(a, m), (m, b)]
    return True, n
def integrals(N=12000):
    from flint import arb_poly
    ctx.prec = 300; w = [1, 6]                    # exact numbers of closed walks of 2n steps on Z^3
    for n in range(2, N//2+1): w.append((2*(2*n-1)*(10*n*n-10*n+3)*w[-1] - 36*(n-1)*(2*n-1)*(2*n-3)*w[-2])//n**3)
    assert w[2] == 90 and w[3] == 1860
    x = []; c = arb(1)
    for z in w: x.append(arb(z)*c); c = c/36
    b = [arb(1)]; d = [arb(1)]; r = -F(".97")
    for n in range(1, N+1): q = arb(2*n-1)/(2*n); b.append(b[-1]*q); d.append(d[-1]*q*r)
    g = (arb_poly(b)*arb_poly(d)).coeffs()[:N+1]  # 1/sqrt((1-x)(1+.97x))
    W = arb(6).sqrt()/(32*arb.pi()**3)*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()
    T = W - sum(x, arb(0)); gb = max(up(v) for v in g[-12:])*F("1.05"); out = []
    for j in (0, 1):
        s = arb(0)
        for k in range(9):
            v = A(V[k]); q = arb(0)
            for m in range((k+j) % 2, N-k-j+1, 2): q += g[m]*x[(m+k+j)//2]
            s += v*q
        out.append(s + arb(0, 1)*up(Vn*gb*T))
    ctx.prec = 160
    return [arb(o.mid().str(40, radius=False)) + arb(0, 1)*(arb(o.rad()) + arb("1e-30")) for o in out], W
idx = np.arange(256); PAIRS = [(i, i ^ (1 << m)) for m in range(3) for i in range(8) if not i >> m & 1]
def estar(D):                                    # exact rational lower bound: same cube state on all cubes, bonds between cubes by mean fields
    d = float(D); s3 = [((idx >> i) & 1) - .5 for i in range(8)]; H = np.zeros((256, 256)); X = np.zeros((256, 256))
    for i, j in PAIRS:
        H[idx, idx] -= d*s3[i]*s3[j]; a = ((idx >> i) & 1) != ((idx >> j) & 1); H[idx[a], idx[a] ^ (1 << i) ^ (1 << j)] += .5
    for i in range(8): X[idx, idx ^ (1 << i)] += .5
    h = 1.2
    for _ in range(60):
        w, v = np.linalg.eigh(H + h*X); p = v[:, -1]; h = 3*(p@X@p)/8          # field of three outside neighbours
    c = [int(round(z*10**5)) for z in p]; n = sum(z*z for z in c)
    m = [Fr(sum(c[a]*c[a ^ (1 << i)] for a in range(256)), 2*n) for i in range(8)]; e = Fr(0)
    for i, j in PAIRS:
        fl = sum(c[a]*c[a ^ (1 << i) ^ (1 << j)] for a in range(256) if (a >> i & 1) != (a >> j & 1))
        zz = sum(c[a]**2*(1 if (a >> i & 1) == (a >> j & 1) else -1) for a in range(256))
        e += Fr(fl, 2*n) - D*Fr(zz, 4*n) + m[i]*m[j]
    return e/8
al, y, eta, rho, m3 = F("2.2883"), F("1.1206"), F("1.2677"), F("3.5193"), F("3.0001")
s2, s3_, s6 = arb(2).sqrt(), arb(3).sqrt(), arb(6).sqrt()
def chain(tJ, u, w, est, I, c0, own=False, S={}, x1=Fr(4, 5), det=None):
    """tJ = t/J (Fraction), u ball, est lower bound of e*. own=True: constants of a more careful count, else those of the paper. S: factors on single errors."""
    sc = lambda k: F(S.get(k, S.get("all", "1")))
    t = A(tJ)*8/3; K = 2*t*t; v = 1/(2*u+3); B = (3-v)/2; a = ((5+v)/2 + 2/(u+2))/2; D = (5+v-4/(u+2))/4; w = A(w)*sc("window")
    f = F("1.5")*B*t*t + w*K/2; cP, cG, tb = s6*al*t, s6*rho*t, 4*s6*t
    yt = y*t; dl = (3*eta*((1+yt*yt)**72 - 1) + (6 if own else 18)*f*yt*yt/K)*sc("trial")
    def loc(p):
        q0 = p.sqrt(); g = cG*q0/2*sc("g"); q2 = (cP*q0 + tb*g)*sc("q2"); q1 = ((al*t + 4*s2*t*g)/2 + cP*q0 + tb*g)*sc("q1"); return q0, g, q1, q2
    def low(x, p):
        q0, g, q1, q2 = loc(p); e = (6*m3*t)**2/x; g0 = 1/(x-e); g1 = 1/(x-e-6*m3*t) - g0
        return g0, (3*eta*(10*(g0+g1) + (36 if own else 46)*g1)*p + 24*s2*t*q1*g/K)*sc("below") + F(".75")*B*g0*p + 3*f*p/K
    p = arb(1)
    for _ in range(80):
        g0, E = low(A(x1), p); n = up(K/(1-A(x1))*((g0-1)*(1+F(".75")*(a+B)) + dl + E + w))
        p = n if n < p else p
    p = up(p*sc("p")); q0, g, q1, q2 = [up(z) for z in loc(p)]
    g0, E = low(arb(1), p); om = dl + F(".75")*(g0-1)*(a+B) + E + w
    es = A(est); Ap = (es-om)/(3*g0); ze = (om+g0-1)/(3*g0*(1-D))*sc("zeta")
    R = {"field": (F("1.125")*p*K + w*K/2)/K, "O,A,D": (120 if own else 540)*al*y*t*t*p/K, "D,Oh": 132*yt*q1*eta, "D,B": 132*al*y*y*t**3*q1/K,
         "D,A,D": 1920*(1 if own else s3_)*al*y*y*t**3*q0/K, "O,R,O": (6*m3*t*p + (3/s2 if own else F("4.3"))*rho*t*q1*g)/K, "O,R,D": 768*rho*y*t*t*(q2+s2*g)/K,
         "D,R,D": 4224*rho*y*y*t**3*q0/K, "F": ((48*yt*q1 if own else 12*yt*q1 + 72*yt*q0)*f + 396*yt*yt*f)/K}
    dC = sum((R[k]*sc(k) for k in R), arb(0))
    l = arb(3); i0 = 1-(-l).exp(); ka = 4*(1-(-2*l).exp()); n = F(".5")+3*yt; zz = [3*yt, q0/2+yt/2+6*yt*q0]; z = zz[0] if zz[0] > zz[1] else zz[1]
    z = up(z); h = (3 if own else 6)*eta*K + f + 33*rho*y*t*t*(1+s2*q0) + 6*s2*rho*t*q0 + 6*al*y*t*t*q1 + (30 if own else 60)*s3_*al*y*t*t*q0 + 18*yt*f
    h = h*sc("h*")
    eb = (s2/ka*(2*h*(l-1+(-l).exp()) + i0*(4*q0*z+4*n*g) + 6*n*tb*q0 + 2*z*tb + 2*n*f + 2*n*tb*tb + (F(".5")+(3 if own else 6)*yt)*g/s2) + 3*yt*q1)*sc("word")
    ab = 128*l*i0*i0*t*t*sc("overlap"); be = 1/(2*(6*ka*A(c0)).sqrt()); I0, I1 = I
    cr = 1-6*be*(I0+D*I1); c3 = 6*be*(D*I0+I1); l1 = (cr-c3)/(2+D); l2 = c3+D*l1
    if lo(l1) >= 0: L = l1*Ap - l2*ze
    else: L = (cr-c3)/4 - c3*ze
    if not lo(l2) >= 0: return arb(-1)
    V1m = F(".0875")*(1-p) + L - be*(dC*I0 + A(c0)*(I0+F(".97")*I1)) - (Vn+V1)*eb - Vn/ka*(6*A(c0)/ka).sqrt()*ab
    if det is not None: det.update(p=p, om=om, zeta=ze, dC=dC, ebar=eb, hstar=h, g=g, q1=q1, **{"row "+k: R[k] for k in R})
    m2 = lo(V1m/V1); r = 2*m2 - g
    if not r > 0 or not (r.sqrt()-q0) > 0: return arb(-1)
    return lo((r.sqrt()-q0)**2)

def main():
    good = True; ok, n = check_V(); good &= ok; print("V >= max(0,.35+x) on [-1,1]:", ok, "  V(1) =", V1.str(6), " |V|_1 =", Vn.str(6))
    I, W = integrals(); print("Watson", W.str(10), " E[V g]", I[0].str(6), " E[V x g]", I[1].str(6)); Du = lambda u: 1+(u*u-2)/(2*(2*u+3)*(u+2)); cache = {}
    def es(u):
        if u not in cache: cache[u] = estar(Du(u))
        return cache[u]
    print("trial energy of the magnet at D=5/6: %.7f" % float(es(Fr(0)))); good &= es(Fr(0)) >= Fr("0.8132")
    def row(T, grid, w, own=False, S={}):
        worst = None
        for a, b in grid:
            u = A(a) if a == b else hull(a, b); x = max(float(chain(Fr(1, T), u, w, es(a), I, Fr(c, 20), own, S).str(8, radius=False)) for c in range(12, 60, 3))
            worst = x if worst is None else min(worst, x)
        return worst
    Z = Fr(0); G = lambda m: [(Z, Z)] if m == 0 else [(m*k/40, m*(k+1)/40) for k in range(40)]
    for T, um, w, P0 in ((1600, Z, "1/1000", .005), (2000, Fr(1, 3), "1/1000", .004), (2500, Fr(2, 3), "1/1000", .013), (3000, Fr(1), "1/1000", .013), (10000, Fr(1), "1/1000", .034), (10000, Fr(2, 3), "1/200", .022), (3000, Z, "3/200", .015), (10000, Z, "1/40", .015)):
        a = row(T, G(um), Fr(w)); good &= a > P0; print("t <= J/%-5d U <= %-3s J window %-6s claimed %.3f : constants of the paper %.5f, more careful count %.5f" % (T, um*3/4, w, P0, a, row(T, G(um), Fr(w), True)))
    bad = row(1200, G(Z), Fr(1, 1000)); good &= bad < 0; print("control t = J/1200 refused:", bad < 0)
    single = ["g", "q1", "q2", "trial", "below", "field", "O,A,D", "D,Oh", "D,B", "D,A,D", "O,R,O", "O,R,D", "D,R,D", "F", "word", "overlap"]
    for T, g, name in ((1600, [(Z, Z)], "U=0"), (2000, [(Z, Z)], "U=0"), (3000, [(Fr(35, 36), Fr(1))], "U=3J/4")):
        r = {}
        for k in ["p", "zeta", "window"]+single+["all"]:
            a, b = 1., 12.
            if row(T, g, Fr(1, 1000), S={k: "12"}) > 0: r[k] = 12.; continue
            for _ in range(8):
                m = (a+b)/2
                if row(T, g, Fr(1, 1000), S={k: "%.4f" % m}) > 0: a = m
                else: b = m
            r[k] = a
        lowest = min(single, key=lambda k: r[k]); print("factor at which the bound becomes empty, J/%d %s: p %.2f, zeta %.2f, window %.2f, most sensitive single error (%s) %.2f, everything at once %.2f" % (T, name, r["p"], r["zeta"], r["window"], lowest, r[lowest], r["all"]))
    print("ALL OK" if good else "NOT OK", "peak MB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == "darwin" else 1024))
if __name__ == "__main__": main()

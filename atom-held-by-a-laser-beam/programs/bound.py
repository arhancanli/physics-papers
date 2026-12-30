# Program 1, part 1: the explicit constants of Theorem 1 (Section 4 of the paper).  Units hbar = m_r = e = a = 1.
# All quantities are upper bounds, in mpmath interval arithmetic; upper ends are used.  l = 1 (first order in the momentum): x[n][0], x[n][1].
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
from mpmath import iv, mp
import math
iv.dps = 25
RATIO = '1836.152673426'       # m_p/m_e
class Fl:            # floating point twin, only for the choice of the weights
    mpf = staticmethod(float); exp = staticmethod(math.exp); sqrt = staticmethod(math.sqrt)
def run(X, F, om, N, N1, beta, alpha, C=None, M=None, v1=None, v2=None, spin=True, full=False):
    q = X.mpf
    F, om, alpha = q(F), q(om), q(alpha)
    cl = (q('137.035999') if X is iv else 137.035999) if C is None else q(C)      # C: another speed of light (tests only)
    ke = q(1)/(q(RATIO)+1) if X is iv else 1/(float(RATIO)+1); kp = q(1)-ke      # m_e/M, m_p/M
    M = 1/(kp*ke); k = om/cl; e = X.exp(q(1)); G = F/cl      # G = F/c bounds |curl A|
    s0 = (q('0.7087') if X is iv else .7087) if spin else q(0)     # sqrt2 (g_e/4 m_p/M + 2.7929/2 m_e/M)
    b = [None]+[q(x) for x in beta]
    r1 = lambda d: 1/(e*d); r2 = lambda d: (2/(e*d))**2
    def den(m, B):       # 1/c_m(B), Lemma 2
        eta2 = 1-((1+B)/(1+B/2)**2)**3
        return q(3)/8*(1-eta2)-B*B/2-m*om
    def cm(m, B):
        d = den(m, B)
        if not (d.a if X is iv else d) > 0: raise ValueError('denominator m=%d' % m)
        return 1/d
    Pi = lambda B: (1-B*B)**-1*X.sqrt(1/(1-B*B))
    sq = X.sqrt; up = lambda B, j: sq(1/(1-B)**j)        # (1-B)^(-j/2)
    dn = lambda B, j: sq(1/(1+B)**j)
    z = q(0); R2 = X.sqrt(q(2))      # R2: w^P contracts two directions with a spin matrix behind it
    t = [dict() for _ in range(N+1)]; d = [dict() for _ in range(N+1)]; tau0 = [z]*(N+1); V = [z]*(N+1)
    x = [[dict(), dict()] for _ in range(N1+1)]; dx = [[dict(), dict()] for _ in range(N1+1)]; W = [[z, z] for _ in range(N1+1)]; tau1 = [[z, z] for _ in range(N1+1)]
    g = lambda D, m: D.get(m, z)
    def solve(m, B, y, over, first=False):       # returns weighted norm and gradient norm of the solution for the frequency m, over >= |<u|Y>|
        gp = cm(m, B)*(q(1) if first else Pi(B))*y; f = (q(1) if first else Pi(B))*y
        grad = 2*sq(gp*f+(q(1)/2+B*B/2+m*om)*gp*gp)+B*gp
        ta = over/(abs(m)*om) if m != 0 else over          # for m = 0 'over' is tau itself
        return gp+ta*up(B, 3), grad+ta*up(B, 3)
    def onu(B, m, n):    # weighted norm of (W1, w2, wd) u in order n, frequency m
        if n == 1 and abs(m) == 1: return F/2*up(B, 5)
        if n == 2 and abs(m) == 1: return G/2*(sq(q(1)/5)*up(B, 5)+s0*up(B, 3))
        if n == 4 and abs(m) in (0, 2): return G*G/8*(2 if m == 0 else 1)*sq(q(45)/2)*up(B, 7)
        return z
    def act(n, m, B, lst, dl, lo=1):             # sum of the W parts acting on T_{n-1}, T_{n-2}, T_{n-4} (without T_0)
        s = z
        if n-1 >= lo and n-1 < len(lst): s += F/2*r1(b[n-1]-B)*(g(lst[n-1], m-1)+g(lst[n-1], m+1))
        if n-2 >= lo and n-2 < len(lst): s += G/2*(r1(b[n-2]-B)*(g(dl[n-2], m-1)+g(dl[n-2], m+1))+s0*(g(lst[n-2], m-1)+g(lst[n-2], m+1)))
        if n-4 >= lo and n-4 < len(lst): s += G*G/8*r2(b[n-4]-B)*(g(lst[n-4], m-2)+2*g(lst[n-4], m)+g(lst[n-4], m+2))
        return s
    def ov(n, m, lst, lo=1):                     # |<u| W-parts T>|, the W moved to u
        s = z
        if n-1 >= lo and n-1 < len(lst): s += F/2*dn(b[n-1], 5)*(g(lst[n-1], m-1)+g(lst[n-1], m+1))
        if n-2 >= lo and n-2 < len(lst): s += G/2*(sq(q(1)/5)*dn(b[n-2], 5)+s0*dn(b[n-2], 3))*(g(lst[n-2], m-1)+g(lst[n-2], m+1))
        if n-4 >= lo and n-4 < len(lst): s += G*G/8*sq(q(45)/2)*dn(b[n-4], 7)*(g(lst[n-4], m-2)+2*g(lst[n-4], m)+g(lst[n-4], m+2))
        return s
    for n in range(1, N+1):
        B = b[n]
        # static potential V_n
        if n == 2: V[2] = alpha/4*F*F
        elif n == 3:         # only odd parts in r survive: Lemma 4
            V[3] = 2*(F/2)*(G/2)*k*cm(1, q(0))*(sq(q(45)/2)+2*s0*sq(q(3)))      # both orders, both signs of the frequency are <= c_1
        elif n > 3:
            V[n] = ov(n, 0, t)+(G*G/4*3 if n == 4 else z)+sum((abs(tau0[n-j])*V[j] for j in range(2, n-1)), z)
        tau0[n] = sum((g(t[j], m)*g(t[n-j], m) for j in range(1, n) for m in range(-n, n+1)), z)/2
        for m in range(-n, n+1):
            y = onu(B, m, n)+act(n, m, B, t, d)+sum((g(t[n-j], m)*V[j] for j in range(2, n)), z)
            if m == 0: o = tau0[n]
            elif n == 1: o = z
            else: o = ov(n, m, t)+(G/2*s0 if n == 2 and abs(m) == 1 else z)+(G*G/8*3 if n == 4 and abs(m) == 2 else z)+sum((g(t[n-j], m)*V[j] for j in range(2, n)), z)
            if (y.b if X is iv else y) == 0 and (o.b if X is iv else o) == 0: continue
            t[n][m], d[n][m] = solve(m, B, y, o, n == 1)
        # first order in the motion
        if n > N1: continue
        for m in range(-n, n+1):
            y = [act(n, m, B, [x[i][a] for i in range(N1+1)], [dx[i][a] for i in range(N1+1)]) for a in (0, 1)]
            o = [ov(n, m, [x[i][a] for i in range(N1+1)]) for a in (0, 1)]
            if n >= 3: h = G/2*r1(b[n-2]-B)*(g(t[n-2], m-1)+g(t[n-2], m+1)); y[1] += R2*h; y[0] += (n-2+q(1)/2)*k/M*R2*h; o[1] += R2*h; o[0] += (n-2+q(1)/2)*k/M*R2*h
            if n == 2 and abs(m) == 1: h = G/2*sq(q(3))*up(B, 5); y[1] += h; y[0] += k/(2*M)*h; o[1] += G/2*k/2      # w^P u; its mean in u: only the even part of a_e-a_p, <= (k^2/2)<(q.r)^2>
            tt = g(t[n], m); y[1] += n*k*tt; y[0] += n*n*k*k/(2*M)*tt
            tu = tau0[n] if m == 0 else tt; o[1] += n*k*tu; o[0] += n*n*k*k/(2*M)*tu
            for j in range(2, n):
                i = n-j
                h0 = (g(x[i][0], m)+g(x[i][1], m)*j*k/M)*V[j]+g(t[i], m)*W[j][0]; h1 = g(x[i][1], m)*V[j]+g(t[i], m)*W[j][1]
                y[0] += h0; y[1] += h1; o[0] += h0; o[1] += h1
            if m == 0:
                W[n] = [o[0], o[1]]
                o = [sum((g(t[j], mm)*g(x[n-j][0], mm)+(g(x[j][0], mm)+n*k/M*g(x[j][1], mm))*g(t[n-j], mm) for j in range(1, n) for mm in range(-n, n+1)), z)/2,
                     sum((g(t[j], mm)*g(x[n-j][1], mm)+g(x[j][1], mm)*g(t[n-j], mm) for j in range(1, n) for mm in range(-n, n+1)), z)/2]
            for a in (0, 1): x[n][a][m], dx[n][a][m] = solve(m, B, y[a], o[a])
    # residual at weight 0
    S = lambda D: sum(D.values(), z); O = q(0)
    def W1(n, D): return F*r1(b[n])*S(D)
    def w2(n, D, dD): return G*(r1(b[n])*S(dD)+s0*S(D))
    def wd(n, D): return G*G/2*r2(b[n])*S(D)
    R = [z, z, z]
    parts = {}
    def add(name, a, val): R[a] += val; parts[name] = parts.get(name, z)+val
    add('W1 T_N', 0, W1(N, t[N]))
    for n in range(max(1, N-1), N+1): add('w2 T', 0, w2(n, t[n], d[n]))
    for n in range(max(1, N-3), N+1): add('wd T', 0, wd(n, t[n]))
    if N <= 3: add('wd u', 0, G*G/2*sq(q(45)/2))          # w_4 T_0 is in no Y_n if N <= 3
    for i in range(1, N+1):
        for j in range(2, N+1):
            if i+j > N: add('T V', 0, S(t[i])*V[j])
    if N1 >= 1:
        for a in (0, 1):
            add('W1 T1_N1 ^P%d' % a, a, W1(N1, x[N1][a]))
            for n in range(max(1, N1-1), N1+1): add('w2 T1 ^P%d' % a, a, w2(n, x[n][a], dx[n][a]))
            for n in range(max(1, N1-3), N1+1): add('wd T1 ^P%d' % a, a, wd(n, x[n][a]))
    for n in range(0, N+1):
        if n+2 > N1:
            h = G*(R2*r1(b[n])*S(t[n]) if n else sq(q(3))); add('wP T ^P1', 1, h); add('wP T ^P0', 0, (n+q(1)/2)*k/M*h)
        if n > N1 and n: add('[K,T] ^P1', 1, n*k*S(t[n])); add('[K,T] ^P0', 0, n*n*k*k/(2*M)*S(t[n]))
    for i in range(1, N1+1):
        X0, X1 = S(x[i][0]), S(x[i][1])
        for j in range(2, N+1):
            if i+j > N1: add('T1 V ^P0', 0, (X0+X1*j*k/M)*V[j]); add('T1 V ^P1', 1, X1*V[j])
        for j in range(2, N1+1):
            add('T1 V1', 0, X0*W[j][0]+X1*j*k/M*W[j][0]); add('T1 V1 ^P1', 1, X0*W[j][1]+X1*W[j][0]+X1*j*k/M*W[j][1]); add('T1 V1 ^P2', 2, X1*W[j][1])
        add('[K,T1] ^P0', 0, i*i*k*k/(2*M)*X0); add('[K,T1] ^P1', 1, i*k*X0+i*i*k*k/(2*M)*X1); add('[K,T1] ^P2', 2, i*k*X1)
        h = G*R2*r1(b[i]); add('wP T1', 0, h*(i+q(1)/2)*k/M*X0); add('wP T1 ^P1', 1, h*(X0+(i+q(1)/2)*k/M*X1)); add('wP T1 ^P2', 2, h*X1)
    for i in range(1, N+1):
        for j in range(2, N1+1):
            if i+j > N1: add('T V1 ^P0', 0, S(t[i])*W[j][0]); add('T V1 ^P1', 1, S(t[i])*W[j][1])
    c0 = [F/2*(cm(1, q(0))+cm(-1, q(0)))+sum((S(t[n]) for n in range(2, N+1)), z), sum((S(x[n][0]) for n in range(1, N1+1)), z), sum((S(x[n][1]) for n in range(1, N1+1)), z)]
    dV = sum(V[3:], z); w0 = sum((w[0] for w in W), z); w1 = sum((w[1] for w in W), z)
    return dict(R=R, c0=c0, V=V, dV=dV, w0=w0, w1=w1, parts=parts, t=t, x=x, M=M, k=k, G=G, W=W)
def best_beta(F, om, N, N1, v1, v2, alpha=4.6):       # floating point search for the weights
    import random
    rnd = random.Random(1); f = lambda b: (lambda r: r['R'][0]+r['R'][1]*v1+r['R'][2]*v2)(run(Fl, F, om, N, N1, b, alpha))
    cur = [0.42*(1-(i+.0)/(N+.3)) for i in range(N)]; best = None
    while best is None:
        try: best = f(cur)
        except ValueError: cur = [c*.9 for c in cur]
    s = .03
    for it in range(4000):
        c = [x+rnd.gauss(0, s) for x in cur]
        if not (all(c[i] > c[i+1]+.004 for i in range(N-1)) and c[-1] > .004 and c[0] < .6): continue
        try: y = f(c)
        except ValueError: continue
        if y < best: best, cur = y, c
        elif it % 400 == 399: s *= .6
    return [round(c, 4) for c in cur], best
if __name__ == '__main__':
    guard()
    om = 45.5633525291/1064*(1+1/float(RATIO)); F = 4.2013e-5; v1 = 3.76e-7; v2 = 1.84e-13; T1s = 2.4188843265864e-17*(1+1/float(RATIO))
    print('Time until the error term (rate x t) reaches 0.01; 1064 nm, 1 W, nominal waist 1 um; weights from a search, evaluated in interval arithmetic')
    for N, N1 in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 4), (8, 5)):
        b, _ = best_beta(F, om, N, N1, v1, v2, 4.5494); r = run(iv, '4.2014e-5', repr(om), N, N1, [str(x) for x in b], '4.5494'); y = r['R'][0]+r['R'][1]*v1+r['R'][2]*v2
        y = float(y.b)/T1s; print('order=%d N1=%d rate_per_s=%.4g time=%.4g weights=%s' % (N, N1, y, .01/y, b))
    try: run(iv, '4.2014e-5', repr(om), 9, 5, [str(x) for x in (.2, .17, .14, .11, .08, .06, .04, .02, .001)], '4.5494'); print('CONTROL FAILED: order 9 accepted')
    except ValueError as ex: print('control: order 9 is refused (%s)' % ex)
    print('RESULT bound done')

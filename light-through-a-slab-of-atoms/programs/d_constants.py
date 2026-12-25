# Second certificate of the constants of Lemmas 4.1, 4.2, 4.3 and of the static norm in Lemma 7.1 (ball arithmetic, python-flint). Written separately from a_constants.py:
# other cells (width 1/200), functions enclosed directly on the cells, suprema over r0 taken on cells of r0, other tail point.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, mem
guard()
from flint import arb, ctx
ctx.prec = 80; pi = arb.pi(); H = arb(1)/200; X = 24; N = 200*X
def hi(x): return arb(x.upper())                                  # exact upper end
def big(a, b): return a if bool(a >= b) else b if bool(b >= a) else hi(a)+hi(b)
def Bn(n, x): return (-x*x/4).hypgeom([], [arb(n+1)])/(arb(2)**n*arb(n+1).gamma())      # J_n(x)/x^n
k = arb(1)/10; P = 2*pi; lam = 1-k/P; rm = P-k; nu = (1-(k/rm)**2).sqrt(); sm = rm*nu; E = sm.exp()
e0 = hi(2/(E-1)); e1 = hi(2*sm*E/(E-1)**2); e2 = hi(2*sm**2*E*(E+1)/(E-1)**3)   # eps, rho|eps'|, rho^2 eps'' (decreasing beyond rho = 6)
def cell(i):
    """upper bounds of F and of the numerator m on the cell [iH,(i+1)H]: value at the midpoint + half width * bound of the derivative (from |(J_n/x^n)'| = x |J_{n+1}|/x^{n+1})"""
    m = H*i+H/2; x1 = H*(i+1); x = (H*i).union(x1)
    b = [Bn(n, m) for n in (3, 4, 5)]
    c = []
    for n, v in zip((3, 4, 5), b):
        top = 1/(arb(2)**(n+1)*arb(n+2).gamma()); d = x1*top                      # |J_{n+1}/x^{n+1}| <= 1/(2^{n+1}(n+1)!)
        if i: d2 = 1/(H*i)**n; d = d2 if bool(d2 < d) else d                       # |J_{n+1}| <= 1
        c.append(v+arb(0, 1)*hi(d*H/2))
    g = 48*c[0]; xg1 = -48*x*x*c[1]; x2g2 = 48*x*x*(x*x*c[2]-c[1])               # g, x g', x^2 g''
    F = g*g; F1 = 2*g*xg1; F2 = 2*(xg1*xg1+g*x2g2); A = F2-2*F1+2*F; B = F-F1
    a, bb, f = hi(abs(A)), hi(abs(B)), hi(abs(F)); corr = 2*hi(abs(F1))*e1+f*(2*e1+e2)
    if bool(A >= 0) and bool(B >= 0): mm = big(hi(a/4), bb)*(1+e0)+corr/4+f*e1
    else: mm = (a/4+bb)*(1+e0)+corr/4+f*e1
    return f, hi(mm)
cs = [cell(i) for i in range(N)]; x0 = arb(X); cc = hi((2/pi)/(1-arb(25)/X**2).sqrt())*48**2
tF = lambda x: cc/x**7                                                            # F <= cc/x^7 beyond X
tm = lambda x: cc/x**5*(1+arb(7)/2/x+arb(3)/2/x**2)*(1+e0)+(cc/x**6*(4*e1/4+2*e1)+cc/x**7*(2*e1+e2+4*e1)/4)   # |A|/4+|B| <= cc/x^5 (1+3.5/x+1.5/x^2)
def maj(j, t):
    M = [None]*N; cur = hi(t(x0))
    for i in range(N-1, -1, -1): cur = big(cs[i][j], cur); M[i] = hi(cur)
    return M
def lattice(M, t, p):
    """returns bounds of int_0^inf M and of sup over r0 in (0,1/10] of r0 sum_n M(delta n)/n, delta = 2 pi lam r0. Tails: t(x) <= t(X) (X/x)^p"""
    I = arb(0)
    for v in M: I += v
    I = hi(I*H+t(x0)*x0/(p-1)); T = [None]*(N+1); T[N] = hi(t(x0)/p)
    for i in range(N-1, 0, -1): T[i] = hi(T[i+1]+M[i]*(arb(i+1)/i).log())
    best = arb(0); i = 0
    while bool(H*i <= P*lam/10):
        v = (H*(M[0]+T[1])+M[0]*H/arb(1).exp()) if i == 0 else H*(i+1)*(M[i]+T[i]); best = big(best, hi(v)); i += 1
    return I, best/(P*lam)
IF, SF = lattice(maj(0, tF), tF, 7); Im, Sm = lattice(maj(1, tm), tm, 5)
base = IF/lam+4*SF; C1 = hi((1+e0)/(nu*lam)*base); C2 = hi((1+e0+e1)/(nu**2*(1+nu)*lam)*base); C3 = hi(Im/(2*lam**2)+2/lam*Sm)
print('C1 <= %.4f  C2 <= %.4f  C3 <= %.4f  (paper: 3.43, 1.76, 3.91)' % tuple(float(v.upper()) for v in (C1, C2, C3)))
Wq = arb(0)
for a in range(-12, 13):
    for b in range(-12, 13):
        if a or b:
            s = (P*P*(a*a+b*b)-k*k).sqrt()
            for d in range(1, 13): Wq += d*d*P*(2/s+(P*P*b*b if b else k*k)*(1+s*d)/s**3)*(-s*d).exp()
Wq = hi(Wq+arb(10)**(-20)); print('W <= %.5f  (paper: 0.046)' % float(Wq.upper()))      # rest: |a| or |b| >= 13 or d >= 13, below 1e-30
s = arb(0)                                                        # chains: Bessel function K_0(x) by its integral bound sqrt(pi/(2x)) e^-x
for m in range(1, 31):
    for n in range(1, 31): z = P*n*(m-arb(1)/5); s += 4*m*m*(P*n)**2*(pi/(2*z)).sqrt()*(-z).exp()
s = hi(s+arb(10)**(-20)); st = hi(arb('4.516812')+arb('0.0306')+s*k*k+2*arb('0.1654874'))
print('chains: %.4f q^2 (paper: 0.594 q^2); static norm <= %.5f (paper: below 4.9)' % (float(s.upper()), float(st.upper())))
V = [arb(0)]*13; S = arb(0); tiny = arb(10)**(-20)                  # Lemma 4.1: s >= sqrt(G^2-|G_x|/5-1/100), factor max(1/100, G_y^2). Omitted terms (|a|, |b| or d >= 13) are below 1e-30
for a in range(-12, 13):
    for b in range(-12, 13):
        if a or b:
            G2 = P*P*(a*a+b*b); t = (G2-P*abs(a)/5-arb(1)/100).sqrt(); f = P*(P*P*b*b if b else k*k)/t; G = G2.sqrt(); S += P*P*b*b*G/(G.exp()-1)
            for d in range(1, 13): V[d] += f*(-t*d).exp()
V = [hi(v+tiny*tiny) for v in V]; sm = lambda f: hi(sum((V[d]*f(d) for d in range(1, 13)), arb(0))+tiny); v4 = [sm(f) for f in (lambda d: 1, lambda d: 2**d-1, lambda d: 2**d+arb(2)**(-d), lambda d: d*d)]; S = hi(pi/2*S+tiny)
z = lambda s: 4*arb(s).zeta()*(arb(s).zeta(arb(1)/4)-arb(s).zeta(arb(3)/4))/arb(4)**arb(s); h3, h5, av = z(arb(3)/2)/2, z(arb(5)/2), ((arb(1)/25).hypgeom_2f1(arb(3)/2, arb(3)/2, 1)-1)*25
print('V_1, V_2, V_3 <= %.7f %.4e %.4e ; V, V*, V**, sum d^2 V_d <= %.7f %.7f %.7f %.7f ; (pi/2) sum <= %.5f' % tuple(float(x.upper()) for x in V[1:4]+v4+[S])); print("half sum' |j|^-3 = %s ; sum' |j|^-5 = %s ; mean factor %s" % (h3.str(8), h5.str(8), av.str(6)))
ok = all(bool(x <= arb(y)) for x, y in zip(V[1:4]+v4+[S], ('0.16521', '2.8e-4', '5.2e-7', '0.1655', '0.1661', '0.4143', '0.1664', '1.81'))) and bool(h3 <= arb('4.516812')) and bool(av*h5/4 <= arb('3.06')) and bool(av <= arb('2.4'))
ok = ok and bool(C1 <= arb('3.43')) and bool(C2 <= arb('1.76')) and bool(C3 <= arb('3.91')) and bool(Wq <= arb('0.046')) and bool(s <= arb('0.594')) and bool(st < arb('4.9'))
print('RESULT %s, mem %.0f MB' % ('ok' if ok else 'BAD', mem()))

# Check of explicit formulas of the paper (sympy, mpmath): kernels (7.6) and (9.6), polynomial P, integrals 23/4 and 7/4, the constants of
# Theorem 2.3, the inequalities (6.3) and (8.5), and the response of hydrogen.
import math
import mpmath as mp
import sympy as sp
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print(('ok   ' if cond else 'FAIL ')+name)
x, y, z, w, c, R, u = sp.symbols('x y z w c R u', positive=True); t = sp.symbols('t', real=True)
v = (x, y, z); r = sp.sqrt(x**2+y**2+z**2); at = lambda f: sp.simplify(f.subs({x: 0, y: 0}).subs(z, R).subs(w, u*c/R))
G = sp.exp(-w*r/c)/r; Q = c/sp.pi/(r**2+c**2*t**2); P = u**4+2*u**3+5*u**2+6*u+3
d = lambda i, j: 1 if i == j else 0
check('Q is harmonic: Lap Q + c^-2 d_t^2 Q = 0', sp.simplify(sum(sp.diff(Q, a, 2) for a in v)+sp.diff(Q, t, 2)/c**2) == 0)
Wt = [[sp.diff(Q, v[i], v[j])+d(i, j)*sp.diff(Q, t, 2)/c**2 for j in range(3)] for i in range(3)]
check('divergence of W vanishes at every t', all(sp.simplify(sum(sp.diff(Wt[i][j], v[i]) for i in range(3))) == 0 for j in range(3)))
W = [[at(sp.diff(G, v[i], v[j])-d(i, j)*w**2/c**2*G) for j in range(3)] for i in range(3)]
check('W^(omega) = diag(-(1+u+u^2), -(1+u+u^2), 2(1+u)) e^-u/R^3', all(sp.simplify(W[i][j]*R**3*sp.exp(u)-(0 if i != j else 2*(1+u) if i == 2 else -(1+u+u**2))) == 0 for i in range(3) for j in range(3)))
check('sum |W|^2 = 2 P e^-2u/R^6', sp.simplify(sum(W[i][j]**2 for i in range(3) for j in range(3))-2*P*sp.exp(-2*u)/R**6) == 0)
g2 = sum(at(sp.diff(G, a))**2 for a in v)
check('electric-magnetic kernel: 2 w^2 c^-4 |grad G|^2 = 2 u^2 (1+u)^2 e^-2u c^-2/R^6', sp.simplify(2*(u*c/R)**2/c**4*g2-2*u**2*(1+u)**2*sp.exp(-2*u)/R**6/c**2) == 0)
i1, i2 = sp.integrate(P*sp.exp(-2*u), (u, 0, sp.oo)), sp.integrate(u**2*(1+u)**2*sp.exp(-2*u), (u, 0, sp.oo))
check(f'int P e^-2u = {i1}, int u^2 (1+u)^2 e^-2u = {i2}', i1 == sp.Rational(23, 4) and i2 == sp.Rational(7, 4))
kt = lambda f: sp.lambdify(t, f.subs({x: 0, y: 0, z: 1, c: 1}), 'mpmath')     # time integrals at R = c = 1
EE = mp.quad(lambda s: sum(kt(Wt[i][j])(s)**2 for i in range(3) for j in range(3)), [-mp.inf, -1, 0, 1, mp.inf])
EB = -mp.quad(lambda s: 2*sum(kt(sp.diff(Q, a, t))(s)**2 for a in v), [-mp.inf, -1, 0, 1, mp.inf])
check(f'time domain: (4 pi)/2 int W^2 dt = {mp.nstr(2*mp.pi*EE, 12)}, both mixed terms = {mp.nstr(4*mp.pi*EB, 12)}', abs(2*mp.pi*EE-23) < 1e-8 and abs(4*mp.pi*EB+14) < 1e-8)
s_, k_ = sp.symbols('s_ k_', positive=True); g = s_/z*sp.atan(z/s_)+sp.log(z**2+s_**2)/2; Gk = (1-sp.exp(-k_*z))/(k_**2*z)   # kernels (7.12), (7.14) at c = 1
pairs = ((1/(z**2+s_**2)-sp.diff(g, z, 2), sp.exp(-k_*z)/z+sp.diff(Gk, z, 2)), (1/(z**2+s_**2)-sp.diff(g, z)/z, sp.exp(-k_*z)/z+sp.diff(Gk, z)/z))
def fourier(f, h, om, rr):
    F, H = sp.lambdify(s_, f.subs(z, rr)/sp.pi, 'mpmath'), sp.lambdify(k_, h.subs(z, rr), 'mpmath')
    return abs(2*mp.quadosc(lambda q: F(q)*mp.cos(om*q), [mp.mpf('1e-20'), mp.inf], omega=om)-H(om))
check('transverse kernel (7.12) against its Fourier transform (7.14)', max(fourier(f, h, om, rr) for f, h in pairs for om, rr in ((mp.mpf('1.3'), 1), (mp.mpf('0.4'), 2))) < 1e-10)
lE = lambda n: n/2*math.log(2)+math.lgamma((n+1)/2)-.5*math.log(math.pi)        # log E|g|^n
check('(d!)^1/2 <= 2^d E|g|^d, d < 400', all(.5*math.lgamma(n+1) <= n*math.log(2)+lE(n)+1e-12 for n in range(400)))
check('E|g|^d e^(g^2/8) <= 2 2^d (d!)^1/2, d < 400', all((n+1)/2*math.log(4/3)+lE(n) <= math.log(2)+n*math.log(2)+.5*math.lgamma(n+1) for n in range(400)))
# hydrogen: response of the ground state to x_3, basis r^(2+n) e^(-0.8 r) in the p channel
mp.mp.dps = 40; N = 14; b = mp.mpf('0.8'); I = lambda n, s: mp.factorial(n)/mp.mpf(s)**(n+1)
S, H, D = mp.matrix(N, N), mp.matrix(N, N), mp.matrix(N, 1)
for i in range(N):
    p = 2+i; D[i] = 2*I(p+2, b+1)/mp.sqrt(3)
    for j in range(N):
        q = 2+j; S[i, j] = I(p+q, 2*b)
        H[i, j] = (p*q*I(p+q-2, 2*b)-b*(p+q)*I(p+q-1, 2*b)+b*b*I(p+q, 2*b))/2+I(p+q-2, 2*b)-I(p+q-1, 2*b)
L = mp.cholesky(S); Li = L**-1; ev, U = mp.eigsy(Li*H*Li.T); s = U.T*(Li*D)
a = lambda om: sum(2*s[k]**2*(ev[k]+0.5)/((ev[k]+0.5)**2+om*om) for k in range(N))
C6 = 3/mp.pi*mp.quad(lambda om: a(om)**2, [0, 0.3, 1, 3, 10, mp.inf])
check(f'hydrogen: a(0) = {mp.nstr(a(0), 12)}, C_6 = {mp.nstr(C6, 10)}', abs(a(0)-4.5) < 1e-12 and abs(C6-mp.mpf('6.4990267')) < 1e-7)
r2 = 4*sp.integrate(z**4*sp.exp(-2*z), (z, 0, sp.oo))
check(f'<x^2> = {r2}, so c^2 a_M at leading order = -<x^2>/6 = {-r2/6}', r2 == 3)
print('RESULT ok' if ok else 'RESULT fail')

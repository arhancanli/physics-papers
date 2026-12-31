"""First-order coefficient e_2(b) of the lowest charge-one energy, program A (floating point): Poisson form against a
diagonalisation of D, slope in the field with smooth cut-offs, closed forms in exact arithmetic.   usage: python -B coefficient.py"""
import numpy as np, mpmath as mp
from numpy.polynomial.legendre import leggauss
from scipy.special import gammaln
from common import Tests
from jets import J, Q, kw, points
T = Tests()
def st(x): x = np.clip(np.asarray(x, float), 1e-9, 1-1e-9); f, g = np.exp(-1/x), np.exp(-1/(1-x)); return f/(f+g)
rho = lambda k, kap, Lam: st((k-kap)/kap)*st((Lam-k)/(Lam/2))
chi = lambda E, Lam: st((5*Lam-abs(E))/Lam)
def gl(n, a, b): x, w = leggauss(n); return a+(b-a)*(x+1)/2, w*(b-a)/2
sp = lambda k: (lambda W: (k**2/W**5-.5/W**3+(k-W)/3+1/(6*W))/np.pi)(np.sqrt(1+k*k))
def F(k, c, b, Lam):
    if b == 0: W = np.sqrt(1+k*k); return 2*np.pi*(1/(k*k*W)+2/(W*((W+k)**2-1)))
    xi = k*k*(1-c*c)/(2*b); n = np.arange(int(xi+12*np.sqrt(xi)+40)); P = np.exp(n*np.log(max(xi, 1e-300))-xi-gammaln(n+1))
    W = np.sqrt(1+k*k*c*c+2*b*n); V = np.sqrt(W*W+2*b); h = lambda W: chi(W, Lam)**2/(W*((W+k)**2-1))
    return 2*np.pi*(P*(chi(W, Lam)**2/(k*k*W)+(1-c*c)*h(W)+(1+c*c)*h(V))).sum()
def direct(k, c, b, Lam, blocked=1, N=90):   # definition of lambda_1(0): D as a matrix, coherent state, functions of D by diagonalisation
    A = np.diag(np.sqrt(np.arange(1, N)), 1); px, py = np.sqrt(b/2)*(A+A.T), np.sqrt(b/2)*(A-A.T)/1j
    s = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)]; z = np.zeros((2, 2))
    al = [np.block([[z, q], [q, z]]) for q in s]; be = np.diag([1., 1, -1, -1]); s0 = np.sqrt(1-c*c)
    D = np.kron(px, al[0])+np.kron(py, al[1])+np.kron(np.eye(N), -k*c*al[2]+be); E, q = np.linalg.eigh(D)
    xi = k*k*s0*s0/(2*b); n = np.arange(N); co = np.exp(.5*(n*np.log(max(xi, 1e-300))-xi-gammaln(n+1)))
    v = [co*ph**n for ph in (1, -1, 1j, -1j) if abs(((co*ph**n).conj()@px@(co*ph**n)).real+k*s0) < 1e-6*(1+k)][0]
    X = chi(E, Lam)**2; G = np.where(E > 0, X/(k+abs(E)-1), -blocked*X/(k+abs(E)+1)); g = lambda f, u: ((abs(q.conj().T@u)**2)*f).sum()
    up = np.array([1, 0, 0, 0.]); eps = [np.array([c, 0, -s0]), np.array([0, 1, 0])]
    return -2*np.pi/k*sum(g(G, np.kron(v, sum(e[i]*al[i] for i in range(3))@up)) for e in eps)+2*np.pi/k**2*g(X*np.sign(E), np.kron(v, up))
pts = ((.8, .3, .25), (1.5, .6, .2), (2.2, -.4, .25)); a = [F(*p, 4.) for p in pts]; d = [direct(*p, 4.) for p in pts]
T.test('Poisson form, F_b(k) at three points against diagonalisation of D', max(abs(x-y) for x, y in zip(a, d)) < 1e-8, ' '.join(f'{x:.8f}' for x in a))
T.control('sign of the forbidden pairs reversed', max(abs(x-direct(*p, 4., -1)) for x, p in zip(a, pts)) > .1)
bad = [0, 0]
for y in points:   # u = W^2 + x: derivatives in u; then the primitive as a series in k
    k, w = kw(y); r = J(w*w, 1).sqrt(w); g = r.inv(); h = (r*((r+k)*(r+k)-1)).inv(); tg = k**2/w**5-1/(2*w**3)+(k-w)/3+1/(6*w)
    bad[0] += k**2*(Q(2, 3)*2*g.a[2][0]+Q(4, 3)*k**2*2*h.a[2][0]+Q(8, 3)*h.a[1][0]) != tg
    K = J(k, 1); V = J(w*w, 2*k, 1).sqrt(w); i = V.inv(); bad[1] += (K*K*K*i*i*i*Q(1, 3)-K*i*Q(1, 2)-K*(V-K)*Q(1, 6)).a[1][0] != tg
k, w = kw(Q(10**8)); T.test('slope density, exact arithmetic: density, primitive, limit -1/4', bad == [0, 0] and abs(k**3/(3*w**3)-k/(2*w)-k*(w-k)/6+Q(1, 4)) < Q(1, 10**12))
def e2diff(b, kap, Lam):
    e = [kap, 1.5*kap, 2*kap, Lam/2, .75*Lam, Lam] if 4*kap < Lam else [kap, Lam]; cs, wc = gl(24, 0, 1)
    return sum(sum(q*rho(k, kap, Lam)**2*k*k/(2*np.pi**2)*sum(u*(F(k, c, b, Lam)-F(k, 0, 0, Lam)) for c, u in zip(cs, wc)) for k, q in zip(*gl(30, p1, p2))) for p1, p2 in zip(e[:-1], e[1:]))/b
def srho(kap, Lam):
    e = np.concatenate([[kap, 1.5*kap, 2*kap], np.geomspace(2*kap, Lam/2, 12)[1:], [.75*Lam, Lam]]); return sum((lambda x, q: (q*rho(x, kap, Lam)**2*sp(x)).sum())(*gl(60, p, q)) for p, q in zip(e[:-1], e[1:]))
s0 = srho(.5, 4.); v = {b: e2diff(b, .5, 4.) for b in (.2, .1, .05, .025, .0125)}
print(f'kappa=1/2, Lambda=4: s_rho = {s0:+.7f};  (e_2(b)-e_2(0))/b:', ' '.join(f'b={b}: {x:+.6f}' for b, x in v.items()))
T.test('slope tends to s_rho', abs(2*v[.0125]-v[.025]-s0) < 2e-5)
for kap, Lam, b in ((.5, 4., .2), (.5, 4., .05), (.2, 6., .1)): print(f'COMPARE {kap} {Lam} {b} {-4*np.pi*e2diff(b, kap, Lam):.6f}')
co = {(q, L): -4*np.pi*srho(q, L) for q, L in ((.5, 4), (.1, 10), (.01, 10), (.01, 100), (.001, 1000))}
print('coefficient of alpha/(2 pi) for b -> 0:', ' '.join(f'({q},{L}): {x:.5f}' for (q, L), x in co.items()))
T.test('coefficient near 1 for wide cut-offs', abs(co[(.001, 1000)]-1) < .01); T.control('narrow cut-offs (1/2, 4) taken for wide ones', abs(co[(.5, 4)]-1) > .5, f'{co[(.5,4)]:.4f}')
mp.mp.dps = 30
def npair(k): u = 1+k*k; g = lambda x: (lambda W: -(1-1/W)/2/(W+k-1)/k)(mp.sqrt(x)); t = mp.taylor(g, u, 2); return k*k*(mp.mpf(8)/3*k*k*t[2]+mp.mpf(8)/3*t[1])/mp.pi
an = -4*mp.pi*mp.quad(npair, [mp.mpf('1e-12'), .2, 1, 5, 50, mp.inf]); T.test('only positive intermediate states, no Coulomb term: 5/6', abs(an-mp.mpf(5)/6) < 1e-6)
T.control('theory without pairs', abs(an-1) > .05, mp.nstr(an, 8)); T.end()

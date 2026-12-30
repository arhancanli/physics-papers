# Tests in floating point, written from the text; only the bounds M(i,j) are imported, to be tested: algebra on random data, field by a Fourier-Bessel integral, derivatives of the internal propagator by differences, own evaluation of eps_P.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
guard()
import numpy as np
from scipy.special import iv as bi, ive
from scipy.linalg import expm
rng = np.random.default_rng(5); ok = lambda name, x, tol: print('  %-86s %.2e %s' % (name, x, 'ok' if x <= tol else 'BAD'))
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1]).astype(complex); s = [sx, sy, sz]; e2 = np.eye(2); se = [np.kron(a, e2) for a in s]; sn = [np.kron(e2, a) for a in s]
print('A. algebra')
S = np.array([0, 1, -1, 0])/np.sqrt(2)+0j; B4 = np.array([S]+[se[i]@S for i in range(3)]).T; tr = lambda X: B4.conj().T@X@B4     # basis S, |x>, |y>, |z>, |i> = sigma_e,i S
ok('basis orthonormal', abs(B4.conj().T@B4-np.eye(4)).max(), 1e-14)
def cross(b): return np.array([[0, -b[2], b[1]], [b[2], 0, -b[0]], [-b[1], b[0], 0]])
def FB(b): X = np.zeros((4, 4), complex); X[1:, 1:] = 1j*cross(b); return X
def KB(b, ph=1): X = np.zeros((4, 4), complex); X[1:, 0] = np.array(b)*ph; X[0, 1:] = np.array(b)*np.conj(ph); return X
PT = np.diag([0, 1, 1, 1.]).astype(complex); mue, mun, b = 1.3, .37, rng.normal(size=3)
ok('(mu_e s_e - mu_n s_n).B = mu_-F.B + mu_+(|B><S|+hc)', abs(tr(sum(b[i]*(mue*se[i]-mun*sn[i]) for i in range(3)))-(mue-mun)*FB(b)-(mue+mun)*KB(b)).max(), 1e-14)
ok('s_e.s_n = 4 P_T - 3', abs(tr(sum(se[i]@sn[i] for i in range(3)))-4*PT+3*np.eye(4)).max(), 1e-14)
p, m, d, w = 1.1, .9, .3, 7.; Bs, B1 = rng.normal(size=3), rng.normal(size=3)
def Hrot(th): 
    U = np.diag(np.exp(-1j*th*np.diag(PT).real)); H = (w-d)*PT+m*FB(Bs+B1*np.cos(th))+p*KB(Bs+B1*np.cos(th)); return U.conj().T@H@U-w*PT
H1 = -d*PT+m*FB(Bs)+p/2*KB(B1); up = np.zeros((4, 4), complex); h1 = p*np.array([[0]*4]+[[Bs[i], 0, 0, 0] for i in range(3)])+m/2*FB(B1); h2 = p/2*np.array([[0]*4]+[[B1[i], 0, 0, 0] for i in range(3)])
ok('rotating frame: H = H_1 + h_1 e^{i th} + h_2 e^{2 i th} + hc', max(abs(Hrot(t)-H1-sum(np.exp(1j*n*t)*h+np.exp(-1j*n*t)*h.conj().T for n, h in ((1, h1), (2, h2)))).max() for t in (0., .7, 2.9)), 1e-13)
com = lambda a, b: a@b-b@a; H2 = sum(com(h, h.conj().T)/(n*w) for n, h in ((1, h1), (2, h2)))
def ket(b): v = np.zeros((4, 1), complex); v[1:, 0] = b; return v
Sk = np.eye(4)[:, :1]; dy = lambda b: ket(b)@ket(b).conj().T-np.dot(b, b)*Sk@Sk.T
c = np.cross(B1, Bs); X = ket(1j*c)@Sk.T
ok('H_2 = [p^2(|Bs><Bs|-Bs^2|S><S|) - (pm/2)(|iB1xBs><S|+hc) + (p^2/8)(|B1><B1|-..)]/w', abs(H2-(p*p*dy(Bs)-p*m/2*(X+X.conj().T)+p*p/8*dy(B1))/w).max(), 1e-13)
G = np.diag([-1, 1, 1, 1.])
Hb = lambda d, Bs, B1: -d*PT+m*FB(Bs)+p/2*KB(B1); ok('time reversal: -J H(delta) J^-1 = H(-delta)', abs(-G@Hb(d, Bs, B1).conj()@G-Hb(-d, Bs, B1)).max(), 1e-14)
# general alkali atom, J = 1/2, I = 7/2: time reversal on the full spin space
def spin(j): 
    mm = np.arange(j, -j-1, -1); Jp = np.diag(np.sqrt(j*(j+1)-mm[1:]*(mm[1:]+1)), 1); return [(Jp+Jp.T)/2+0j, (Jp-Jp.T)/2j, np.diag(mm)+0j]
Js, Is = [np.kron(a, np.eye(8)) for a in spin(.5)], [np.kron(np.eye(2), a) for a in spin(3.5)]; F = [a+b for a, b in zip(Js, Is)]; IJ = sum(a@b for a, b in zip(Js, Is)); P4 = (IJ+2.25*np.eye(16))/4; P3 = np.eye(16)-P4
Th = np.kron(expm(-1j*np.pi*spin(.5)[1]), expm(-1j*np.pi*spin(3.5)[1])).real
def HCs(d, Bs, B1): L = sum(Bs[i]*(1.7*Js[i]+.01*Is[i]) for i in range(3)); R = sum(B1[i]*(1.7*Js[i]+.01*Is[i]) for i in range(3)); return -d*P4+P4@L@P4+P3@L@P3+.5*(P4@R@P3+P3@R@P4)
A, B = HCs(d, Bs, B1), HCs(-d, Bs, B1); ok('the same for caesium (I = 7/2, 16 levels)', abs(-Th@A.conj()@np.linalg.inv(Th)-B).max(), 1e-12)
ev, W = np.linalg.eigh(IJ*10+F[2]); g3 = [W[:, i] for i in range(16) if abs(W[:, i].conj()@F[2]@W[:, i]) < 1e-9]
def seq(d, H, n=40): 
    r = np.random.default_rng(1); U = np.eye(16 if H is HCs else 4, dtype=complex)
    for i in range(n): U = expm(-.1j*H(d, r.normal(size=3), r.normal(size=3)*(i % 4 < 2)))@U
    return U
q = [abs(g3[1].conj()@seq(x, HCs)@g3[0])**2 for x in (d, -d)]; ok('Cs 3,0 -> 4,0: P(delta) = P(-delta) = %.6f for a random field sequence' % q[0], abs(q[0]-q[1]), 1e-12)
worst = 0
for _ in range(300):                                                                                    # Lemma P
    hs = [(lambda a: a+a.conj().T)(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))) for _ in range(6)]; dh = [(lambda a: .05*(a+a.conj().T))(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))) for _ in range(6)]; U = V = np.eye(4)
    for a, x in zip(hs, dh): U = expm(-.3j*a)@U; V = expm(-.3j*(a+x))@V
    worst = max(worst, abs(abs(U[3, 0])**2-abs(V[3, 0])**2)/sum(.3*np.ptp(np.linalg.eigvalsh(x))/2 for x in dh))
ok('Lemma P: |P1-P0| / int ||h-c||  (must be <= 1)', worst, 1)
print('B. field by Fourier-Bessel integral, tube radius 3 mm, against the bounds M(i,j)')
W0 = .025; k = 2*np.pi*1420405751.768/299792458; qq, wq = np.polynomial.legendre.leggauss(400); Q = qq*14/W0; wq = wq*14/W0*np.sqrt(2*np.pi)*W0*np.exp(-Q**2*W0**2/2)/(2*np.pi); kap = np.sqrt(Q**2-k**2+0j)
def field(x, y, z):
    x, y, z = np.broadcast_arrays(*np.atleast_1d(x, y, z)); r = np.sqrt(x*x+y*y)+1e-12; e = np.exp(1j*np.multiply.outer(z, Q)); a = np.multiply.outer(r, kap); from scipy.special import jv
    I0, I1 = jv(0, 1j*a), -1j*jv(1, 1j*a); Bz = (e*I0*wq).sum(-1).real; A = (e*I1/kap*wq).sum(-1).real; Br = -(1j*Q*e*I1/kap*wq).sum(-1).real; return np.array([Br*x/r, Br*y/r, Bz]), A
h = 5e-4
def der(f, i, x, y, z, n=1):
    c = {1: [(-2, 1/12), (-1, -2/3), (1, 2/3), (2, -1/12)], 2: [(-2, -1/12), (-1, 4/3), (0, -5/2), (1, 4/3), (2, -1/12)]}[n]; return sum(a*f(x+(i == 0)*j*h, y+(i == 1)*j*h, z+(i == 2)*j*h) for j, a in c)/h**n
f = lambda x, y, z: field(x, y, z)[0]; z = np.linspace(-6*W0, 6*W0, 601); X0 = (1.7e-3, -1.1e-3, z)
lap = sum(der(f, i, *X0, n=2) for i in range(3)); ok('Laplace B_1 = -k^2 B_1', abs(lap+k*k*f(*X0)).max()/abs(lap).max(), 2e-2*1e-1); ok('div B_1 = 0', abs(sum(der(f, i, *X0)[i] for i in range(3))).max()*W0, 1e-6)
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bound_mp.py')).read(); ns = dict(__file__=os.path.abspath(__file__)); exec(compile(src[:src.index('def clock(')], 'bound_mp.py', 'exec'), ns)     # only the bounds M(i,j), to be tested here
Zo = ns['Zone']('0.025', '0.003'); upv = ns['up']; tz = lambda g: np.trapezoid(g, z)
def mx(fun): return max(tz(np.sqrt((fun(3e-3*np.cos(a)*q, 3e-3*np.sin(a)*q, z)**2).sum(0))) for a in (0, .4, .8, 1.2, 1.57) for q in (1., .5))
true = {}
for (i, j), fun in {(0, 0): f, (1, 0): lambda *X: der(f, 0, *X), (0, 1): lambda *X: der(f, 2, *X), (2, 0): lambda *X: der(f, 0, *X, n=2), (0, 2): lambda *X: der(f, 2, *X, n=2), (1, 1): lambda *X: der(lambda *Y: der(f, 0, *Y), 2, *X)}.items():
    true[i, j] = mx(fun); ok('int |d_perp^%d d_z^%d B_1| dz / M  (M = %.4g)' % (i, j, upv(Zo.M(i, j))), true[i, j]/upv(Zo.M(i, j)), 1)
ok('sup |B_1| / M_sup', max(np.sqrt((f(3e-3, 0, z)**2).sum(0)))/upv(Zo.M(0, 0, 'sup')), 1); BSint = tz((f(3e-3, 0, z)**2).sum(0)); ok('int B_1^2 / M_2^2', BSint/upv(Zo.M(0, 0, 'L2'))**2, 1); ok('int A^2', tz(field(3e-3, 0, z)[1]**2)/upv(Zo.series(0, 0, 'L2', 'A'))**2, 1)
print('C. propagator along the path (1000 m/s, rho = 1 mm + 0.2 mm): differences against bounds')
P, M_, hb = 9.4257525e-24/1.054571817e-34, 1.6735328e-27, 1.054571817e-34; mm = (9.2847646917e-24-1.41060679545e-26)/hb; P = (9.2847646917e-24+1.41060679545e-26)/hb; hM = hb/M_; w0 = 2*np.pi*1420405751.768; v = 1000.; b1 = np.pi/2*v/np.sqrt(2*np.pi)/W0/P; L, D0 = 1., 6*W0; T = (L+2*D0)/v; B0 = 2e-7; De = np.pi/2*v/L
zz = np.linspace(-.2, .2, 1601); from scipy.interpolate import RectBivariateSpline
rr = np.linspace(0, 3.2e-3, 17); tabz = np.array([field(r, 0, zz)[0][2] for r in rr]); tabr = np.array([field(max(r, 1e-6), 0, zz)[0][0]/max(r, 1e-6) for r in rr]); Sz, Sr = RectBivariateSpline(rr, zz, tabz, kx=4, ky=5), RectBivariateSpline(rr, zz, tabr, kx=4, ky=5)
def amp(y, V, dl, n=6000):
    """a = <z|U|S> for end point y (offset from (1 mm,0,L+D0)), velocity V; backward straight path"""
    t = (np.arange(n)+.5)*T/n; X = np.array([1e-3, 0, L+D0])[:, None]+np.array(y)[:, None]+np.array(V)[:, None]*(t-T); r = np.hypot(X[0], X[1]); H = np.zeros((n, 4, 4), complex)
    for z0 in (0., L):
        u = np.clip(X[2]-z0, -.2, .2); on = abs(X[2]-z0) < .2; bz = b1*Sz.ev(r, u)*on; br = b1*Sr.ev(r, u)*on
        for i, c in ((1, X[0]*br), (2, X[1]*br), (3, bz)): H[:, i, 0] += P/2*c; H[:, 0, i] += P/2*c
    H[:, 1, 1] = H[:, 2, 2] = H[:, 3, 3] = -dl; H[:, 1, 2] = -1j*mm*B0; H[:, 2, 1] = 1j*mm*B0; e, Wv = np.linalg.eigh(H); E = np.einsum('nij,nj,nkj->nik', Wv, np.exp(-1j*e*T/n), Wv.conj()); a = np.eye(4)[0]+0j
    for x in E: a = x@a
    return a[3]
V0 = np.array([0, 0, v]); y0 = np.array([.2e-3, 0, 0]); e = np.eye(3); hy, hv = 4e-4, np.array([.4, .4, 2.]); a0_ = amp(y0, V0, De); a1_ = amp(y0, V0, -De); ok('evenness |a(delta)|^2 = |a(-delta)|^2 = %.6f' % abs(a0_)**2, abs(abs(a0_)**2-abs(a1_)**2), 1e-12)
Gd = {}
for dl in (De, -De):
    G_ = lambda y, i: np.conj(amp(y, V0, dl))*(amp(y, V0+hv[i]*e[i], dl)-amp(y, V0-hv[i]*e[i], dl))/2/hv[i]; Gd[dl] = sum((G_(y0+hy*e[i], i)-G_(y0-hy*e[i], i))/2/hy for i in range(3))
lapa = sum(amp(y0+hy*e[i], V0, De)+amp(y0-hy*e[i], V0, De)-2*a0_ for i in range(3))/hy**2; dza = (amp(y0+hy*e[2], V0, De)-amp(y0-hy*e[2], V0, De))/2/hy
mu = lambda i, j: P*b1/2/v*true[i, j]; j0, ix, iz = mu(0, 0), mu(1, 0), mu(0, 1)
ok('|d_z a| = %.3f /m against delta/v + small' % abs(dza), abs(dza)/(De/v*abs(a0_)*1.01), 1); ok('|Laplace a| = %.4g against k^2 2 j0 + sum (2 i)^2 = %.4g' % (abs(lapa), k*k*2*j0+8*ix**2+4*iz**2), abs(lapa)/(k*k*2*j0+8*ix**2+4*iz**2), 1)
wey = 4*2*ix*ix*T+De/v*iz*T+2*iz*iz*T+k*k*j0*T; ok('|div (conj a dV a)| = %.3g against %.3g' % (abs(Gd[De]), wey), abs(Gd[De])/wey, 1); print('    Weyl term: odd part (hbar/M)|Im G(+) - Im G(-)|/2 = %.2e (floating point), bound used %.2e' % (hM*abs(Gd[De].imag-Gd[-De].imag)/2, hM*wey))
print('D. own evaluation of eps_P for row A1 (one speed 1000 m/s, 0.2 uT, 1 nT, 0.1 nT), integrals of part B')
be = np.hypot(1e-9, 1e-10); bh = b1*np.sqrt((f(3e-3, 0, z)**2).sum(0)).max(); Lm = 62.4; st = mm*be*T/.05; sg = 1e-4; tau = hM/2/sg; n0 = (P*B0)**2/w0; fz = P*bh; Fs = P*(B0+be); dm = 1.1*De
E = {}; E['BS'] = P*P*b1*b1/8/w0*BSint/v*2; E['static'] = 2*P*P/w0*B0*1e-9*T; I_ = lambda n: (n*ix+st, n*ix+st, n*iz+st); E['recoil'] = hM/2*((k*k*j0+sum(x*x for x in I_(1)))*L/v+(2*k*k*j0+sum(x*x for x in I_(2)))*2*D0/v)
E['weyl'] = hM*(4*I_(2)[0]*(ix*T+st*T)+(dm/v)*iz*T+I_(2)[2]*(iz*T+st*T)+k*k*j0*T); E['second'] = T*(3**.5*tau**2*T*2*(9*2*max(mu(2, 0), mu(1, 1), mu(0, 2))+2*sum(I_(2))**2)/2)
def osc(f_, t): g1 = (Fs+1.25*f_)/w0; X = dm+2*Fs+f_; Vh = Fs+1.5*f_; g2 = np.pi/2/w0*(v*Lm*(P*be+1.25*f_)/w0+g1*(X+Vh)); h2 = 2*(Fs+f_)**2/w0; return (3*v*Lm*g2+g2*(X+Vh+h2)+g1*h2)*t
E['osc'] = osc(0, T)+osc(fz, 4*D0/v); E['ends'] = P*be/w0; Eau, t0, Bau, vau = 5.1338e11, 2.4202e-17, 2.3492e5, 2.18650e6
E2 = (w0*b1/Eau)**2*tz(field(3e-3, 0, z)[1]**2)/v/t0*2; Es = w0*b1*abs(field(3e-3, 0, z)[1]).max()/Eau; mot = v/vau*(B0+be+bh)/Bau; E['atom'] = np.sqrt(180)*(E2+2*Es*mot*4*D0/v/t0)+4.018/2*(B0+be+bh)/Bau*Es*4*D0/v/t0
rho = np.sqrt(1e-6+2e-3*sg*np.sqrt(np.pi/2)+2*sg*sg); Qk = P*b1/2/v*tz(abs(f(3e-3, 0, z)[0]))/3e-3*rho; qs = mm*1e-10*T; E['perp'] = 2*n0*T*(Qk+qs/2)**2+4*(Qk+qs/2)*(mm/w0*B0*2*Qk+P*P/w0*B0*1e-10*T+2*E['BS'])
eP = 2*(E['recoil']+E['second']+E['osc']+E['ends']+E['atom'])+2*E['ends']+E['weyl']+E['BS']+E['static']+E['perp']; e1 = P*b1/2/v**2*2*W0**2*2; sl = .5*L/v*np.sin(1.1*np.pi/2)-e1*(1+dm*L/v)-4*T*(Qk+qs/2)**2
print('   '+', '.join('%s %.2e' % a for a in E.items())); print('   eps_P %.3e, slope %.4f T, centre %.3e of w0  (program 1, row A1: 2.364e-06, 0.4056, 6.531e-13)' % (eP, sl/(L/v), eP/sl/w0)); ok('own value below program 1, ratio', eP/2.364e-6, 1)
print('E. slope and fringe on single paths (H_1 only, central differences) against (7.5), (7.6)')
Rk = P*b1/2/v*tz(abs(f(3e-3, 0, z)[0]))/3e-3; th0 = P*b1*np.sqrt(2*np.pi)*W0/v; bz3 = tz(abs(f(3e-3, 0, z)[2]-f(0, 0, z)[2]))/tz(f(0, 0, z)[2]); td = L/v
for q in (.9, 1., 1.1):
    for y in (np.zeros(3), np.array([1.5e-3, 0, 0])):
        h_ = 5.; pp = [abs(amp(y, V0, q*De+u))**2 for u in (-h_, 0, h_)]; dv = (pp[2]-pp[0])/2/h_; Qp = 2*Rk*(1e-3+y[0]); th = th0*(1-bz3); lowb = td/2*np.sin(th)**2*np.sin(q*De*td)-e1*(1+q*De*td)-T*Qp**2
        ok('eps = %.1f Delta, rho = %.1f mm: slope %.4f T, lower bound %.4f T; |P - cos^2| %.4f <= %.4f' % (q, 1+y[0]*1e3, -dv/td, lowb/td, abs(pp[1]-np.cos(q*De*td/2)**2), q*De*e1+bz3*th0+Qp**2), max(lowb/(-dv), abs(pp[1]-np.cos(q*De*td/2)**2)/(q*De*e1+bz3*th0+Qp**2)), 1)
print('RESULT done')

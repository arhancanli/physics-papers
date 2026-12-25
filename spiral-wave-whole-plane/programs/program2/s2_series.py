"""Second program, part 1: wave train Q, wave number k and the formal far field U=sum Q_j(psi) r^-j, phi'=sum a_j r^-j, with enclosures
for ALL omega=omega_c+e, |e|<=DELTA: polynomials of degree TD-1 in e (ball arithmetic, python-flint) plus one scalar radius in the l1 norm |c|=sum |c_m| nu^|m|.
usage: s2_series.py OMEGA DELTA OUT.npz PHASE.npz J [SP1.npz|- TD]   (without PHASE ("-"): only the float start and the fixed profile of the phase condition)"""
import sys, numpy as np
from flint import acb, arb, acb_poly, ctx
ctx.prec = 256
a, b, eps = arb(4)/5, arb(1)/20, arb(3)/100
N0, N, J, nu, TD = 90, 300, int(sys.argv[5]), 1.05, int(sys.argv[7]) if len(sys.argv) > 7 else 5
om_s, DE = sys.argv[1], float(sys.argv[2])
Wc = acb(arb(om_s)); omf = float(om_s); UP = 1+1e-9; I = acb(0, 1)
powtab = [arb(1)]
for i in range(4000): powtab.append(powtab[-1]*arb(105)/100)
def fup(x): return float(arb(x).upper())*(1+1e-15)+1e-300
mono = lambda k: acb_poly([0]*k+[1])
def pnorm(p, n): return fup(sum((abs(x)*powtab[abs(i-n)] for i, x in enumerate(p.coeffs())), arb(0)))
class B:                                                  # sum_i e^i p_i (modes -n..n) + ball of radius r in l1_nu, for |e|<=DE
    __slots__ = ("p", "n", "r", "nn")
    def __init__(x, p, n, r=0.): x.p, x.n, x.r, x.nn = p, n, r, None
    def pad(x, n): return x.p if n == x.n else [q*mono(n-x.n) for q in x.p]
    def ns(x):
        if x.nn is None: x.nn = [pnorm(q, x.n) for q in x.p]
        return x.nn
    def mn(x): return sum(v*DE**i for i, v in enumerate(x.ns()))*UP
    def tot(x): return (x.mn()+x.r)*UP
    def __add__(x, y): n = max(x.n, y.n); return B([u+v for u, v in zip(x.pad(n), y.pad(n))], n, (x.r+y.r)*UP)
    def __sub__(x, y): n = max(x.n, y.n); return B([u-v for u, v in zip(x.pad(n), y.pad(n))], n, (x.r+y.r)*UP)
    def __mul__(x, y):
        if isinstance(y, B):
            p = [sum((x.p[i]*y.p[l-i] for i in range(l+1)), acb_poly([0])) for l in range(TD)]
            u, v = x.ns(), y.ns(); r = sum(u[i]*v[l]*DE**(i+l) for i in range(TD) for l in range(TD) if i+l >= TD)
            return B(p, x.n+y.n, (r+x.mn()*y.r+y.mn()*x.r+x.r*y.r)*UP)
        return B([q*acb_poly([acb(y)]) for q in x.p], x.n, fup(abs(acb(y)))*x.r*UP)
    def D(x, k=1): return B([acb_poly([c*(I*(i-x.n))**k for i, c in enumerate(q.coeffs())]) for q in x.p], x.n, 0. if x.r == 0 else float("nan"))
    def K(x):
        o = [[acb(0)]*(2*x.n+1) for _ in range(TD)]
        for l, q in enumerate(x.p):
            for i, c in enumerate(q.coeffs()):
                m = i-x.n; kp = kap(m); f = c*kp
                for t in range(l, TD): o[t][i] = o[t][i]+f; f = f*I*m*kp
        return B([acb_poly(v) for v in o], x.n, (x.r+x.mn()*1.01*3*(DE/omf)**TD)*UP)
    def cut(x, n):
        if n >= x.n: return B(x.pad(n), n, x.r)
        return B([acb_poly(q.coeffs()[x.n-n:x.n+n+1]) for q in x.p], n, x.r)
Kinv = {}
def kap(m):
    if m not in Kinv: Kinv[m] = 1/(1-I*Wc*m)
    return Kinv[m]
z_ = acb_poly([0]); one = B([acb_poly([1])]+[z_]*(TD-1), 0)
def sc(l, r=0.): return B([acb_poly([acb(v)]) for v in list(l)+[0]*(TD-len(l))], 0, r)       # scalar depending on e
OM = sc([arb(om_s), 1, 0]); D = lambda s: s.D()
Z0 = B([z_]*TD, 0)
# ---------- start values
if len(sys.argv) > 4 and sys.argv[4] != "-":
    ph = np.load(sys.argv[4]); q0, k0, pc = ph["q"], float(ph["k"]), ph["pc"]
else:
    st = np.load(sys.argv[6]); u = st["U"][-6]; c = np.fft.fft(u)/len(u); h = len(u)//2
    q0 = np.zeros(2*N0+1, complex)
    for m in range(-h+1, h): q0[m+N0] = c[m % len(u)]
    k0 = float(st["k"]); pc = None
af, bf, ef = .8, .05, .03
m0 = np.arange(-N0, N0+1); kf = 1/(1-1j*omf*m0)
def conv(p, q): return np.convolve(p, q)
def fcoef(q):                                             # f, f_u, f_v (full width) for float coefficient vectors
    n = (len(q)-1)//2; m = np.arange(-n, n+1); v = q/(1-1j*omf*m); w = q-v/af; w[n] -= bf/af
    t = -conv(q, q); t[n:3*n+1] += q; f = conv(t, w)/ef
    d = -2*q; d[n] += 1; fu = conv(d, w)/ef+t/ef; fv = -t/(af*ef); return f, fu, fv
def dmat(q, k, pc):
    n = N0; f, fu, fv = fcoef(q); M = np.zeros((2*n+2, 2*n+2), complex)
    fu = np.pad(fu, 0); idx = m0[:, None]-m0[None, :]+2*n
    M[:-1, :-1] = fu[idx]+fv[idx]*kf[None, :]+np.diag(-k*k*m0**2+1j*omf*m0)
    M[:-1, -1] = -2*k*m0**2*q; M[-1, :-1] = np.conj(pc); return M, f
if pc is None:
    q = q0; k = k0; pc = 1j*m0*q; pc = pc/np.linalg.norm(pc); qr = q.copy()
    for it in range(30):
        pc = 1j*m0*qr; pc = pc/np.linalg.norm(pc)
        M, f = dmat(q, k, pc); r = np.r_[-k*k*m0**2*q+1j*omf*m0*q+f[2*N0:4*N0+1], np.vdot(pc, q-qr)]
        dx = np.linalg.solve(M, -r); q = q+dx[:-1]; q = .5*(q+np.conj(q[::-1])); k += dx[-1].real
        if abs(dx).max() < 1e-14: break
    pc = 1j*m0*q; pc /= np.linalg.norm(pc); np.savez(sys.argv[3], q=q, k=k, pc=pc)
    print("float start: k=%.15f steps %d last %.1e" % (k, it, abs(dx).max())); sys.exit(0)
q, k = q0.copy(), k0
for it in range(8):
    M, f = dmat(q, k, pc); r = np.r_[-k*k*m0**2*q+1j*omf*m0*q+f[2*N0:4*N0+1], np.vdot(pc, q-q0)]
    dx = np.linalg.solve(M, -r); q = q+dx[:-1]; k += dx[-1].real
q = .5*(q+np.conj(q[::-1])); M, f = dmat(q, k, pc); A = np.linalg.inv(M)
PCp = acb_poly([acb(z.real, z.imag) for z in np.conj(pc)[::-1]])          # <pc,g> = coefficient 0 of PC*g
def pcdot(x): return [(lambda l, k: l[k] if len(l) > k else acb(0))((PCp*q).coeffs(), N0+x.n) for q in x.p]
def toB(v): return B([acb_poly([acb(float(z.real), float(z.imag)) for z in v])]+[z_]*(TD-1), (len(v)-1)//2)
kq = arb(k); wcm = Wc.real.mid(); midc = lambda z: acb(z.real.mid(), z.imag.mid())
fl = lambda z: complex(float(z.real.mid()), float(z.imag.mid()))
def applyA(g, s):                                         # approximate inverse on every coefficient in e; real functions; cut to |m|<=N
    P, X = [], []
    for q, si in zip(g.p, s):
        c = q.coeffs(); n = g.n; c += [acb(0)]*(2*n+1-len(c)); v = np.zeros(2*N0+2, complex)
        for m in range(-min(N0, n), min(N0, n)+1): v[m+N0] = fl(c[m+n])
        v[-1] = fl(si); x = A@v; h = [acb(0)]*(N+1)
        for m in range(0, N+1):
            if m <= N0: h[m] = (acb(x[m+N0].real, x[m+N0].imag)+acb(x[N0-m].real, -x[N0-m].imag))/2
            elif m <= n: h[m] = midc((c[m+n]+c[n-m].conjugate())/2/acb(-kq*kq*m*m, wcm*m))
        h[0] = acb(h[0].real); P.append(acb_poly([midc(z.conjugate()) for z in h[:0:-1]]+[midc(z) for z in h])); X.append(acb(x[-1].real))
    return B(P, N), X
def msub(x, d): return B([acb_poly([midc(z) for z in (u-v).coeffs()]) for u, v in zip(x.pad(N), d.pad(N))], N)
iev, ia = 1/eps, 1/a
def fall(u, v):
    w = u-v*ia-one*(b*ia); t = u-u*u; return t*w*iev, ((one-u*2)*w+t)*iev, t*(-iev*ia)
# ---------- wave train: refinement in high precision, then the a-posteriori bound
Q, kk = msub(toB(q), Z0), [acb(arb(k))]+[acb(0)]*(TD-1); Qr = toB(q0)
def FQ(Q, kk): f, fu, fv = fall(Q, Q.K()); kb = sc(kk); return Q.D(2)*(kb*kb)+Q.D()*OM+f, fu, fv
def refine(res, x, xa, nmax):                             # iterate until the residual stagnates
    last = 1e300
    for it in range(nmax):
        g, s = res(x, xa); e = g.mn()+sum(fup(abs(z))*DE**i for i, z in enumerate(s))
        if it > 12 and e > .3*last and e > .3*last2: break
        last2, last = last, e; dx, da = applyA(g, s); x = msub(x, dx); xa = [midc(u-v) for u, v in zip(xa, da)]
    return x, xa, it
Q, kk, its = refine(lambda x, xa: (FQ(x, xa)[0], pcdot(x-Qr)), Q, kk, 90)
g, fu, fv = FQ(Q, kk); sab = lambda s: sum(fup(abs(z))*DE**i for i, z in enumerate(s))
eta = (g.tot()+sab(pcdot(Q-Qr)))*UP
# norm of the approximate inverse and of 1-DF A, columns in the weighted norm
wt = nu**np.abs(m0); wcol = np.r_[wt, 1.]; am = np.abs(A)
al = lambda row: float(((am[:-1]*(wt*row)[:, None]).sum(0)/wcol).max())
dmin = abs(k*k*(N0+1)**2)*(1-1e-9)
al0, al1, al2 = max(al(np.ones(2*N0+1)), 1/dmin)*UP, max(al(np.abs(m0)), (N0+1)/dmin)*UP, max(al(m0**2.), 1/k**2)*UP
alk = float((am[-1]/wcol).max())*UP
cf = lambda q, n, L: (lambda c: np.array([fl(z) for z in (c+[acb(0)]*(2*n+1-len(c)))[n-L:n+L+1]]))(q.coeffs())
fuf, fvf = cf(fu.p[0], fu.n, 2*N), cf(fv.p[0], fv.n, 2*N)
assert (fu.n, fv.n) == (2*N, 2*N)
Lw = (len(fuf)-1)//2; No = N0+Lw; mo = np.arange(-No, No+1)
FU = np.zeros((2*No+1, 2*N0+1), complex)
for j, m in enumerate(m0): FU[m+No-Lw:m+No+Lw+1, j] = fuf+fvf*kf[j]
kf64 = float(kk[0].real.mid()); G = np.zeros((2*No+2, 2*N0+2), complex); G[:-1, :-1] = FU
G[m0+No, m0+N0] += -kf64**2*m0**2+1j*omf*m0
Qf = cf(Q.p[0], N, N0); G[m0+No, -1] = -2*kf64*m0**2*Qf; G[-1, :-1] = np.conj(pc)
E1 = G@A; E1[m0+No, m0+N0] -= 1; E1[-1, -1] -= 1
wo = np.r_[nu**np.abs(mo), 1.]; gam = 4*(2*N0+20)*2**-53
Zf = float(((np.abs(E1)*wo[:, None]).sum(0)/wcol).max()); Zr = float((((np.abs(G)*wo[:, None]).sum(0)@am)/wcol).max())*gam*3
nfu, nfv = fu.tot(), fv.tot(); var = lambda x: x.r+sum(v*DE**i for i, v in enumerate(x.ns()) if i > 0)
Qtail = (Q.D(2)-Q.cut(N0).D(2)).mn()*2*k*UP
Zt = (nfu+nfv/(1.36*(N0+1)))/dmin+float(np.abs(pc).max())/dmin
Zom = DE*(al1+.37*nfv*al0)*2+(var(fu)+var(fv))*al0+2*var(sc(kk))*(k+var(sc(kk)))*al2+(2*k*var(Q.D(2))+2*var(sc(kk))*Q.D(2).mn())*alk
Zfl = (nfu+nfv)*1e-14*al0   # double rounding of the coefficients of f_u, f_v
Zq = (max(Zf+Zr, Zt)+Qtail*alk+Zfl+Zom+1e-14*al2*2)*UP
# second order: f''' = -6/eps, |f_uu|, |f_uv| in the algebra norm
nQ = Q.tot(); fuu = 33.4*(2+6*nQ+2.5*nQ+.2)*1.2; fuv = 41.7*(1+2*nQ); c2 = (.5*fuu+fuv)*al0**2+2*abs(k)*alk*al2+alk**2*(Q.D(2).mn()); c3 = 100*al0**3+alk**2*al2
y = eta/(1-Zq)*1.01
assert Zq < .5 and eta+Zq*y+c2*y*y+c3*y**3 <= y*(1+1e-6) and Zq+2*c2*1.01*y+3*c3*(1.01*y)**2 < 1, (Zq, eta, c2*y)
y *= 1.01; r0, r1, r2, rk = al0*y, al1*y, al2*y, alk*y
Zt2 = (Zq+(fuu+fuv+fuv)*r0*al0*2+(2*rk*k*2+rk**2)*al2+2*abs(k)*r2*alk*2)*UP; assert Zt2 < .5
print("wave train: omega %s +- %.0e  k=%.16f (d/domega %.6f %.3f) +- %.1e  residual %.1e  |A| %.2f %.2f %.2f k-row %.2f  contraction %.3f, steps %d" % (om_s, DE, float(kk[0].real), float(kk[1].real), float(kk[2].real), rk, eta, al0, al1, al2, alk, Zt2, its), flush=True)
# ---------- orders 1..J
def RB(x, r): return B(x.p, x.n, (x.r+r)*UP)
U, U1, U2, aa = [RB(Q, r0)], [RB(Q.D(), r1)], [RB(Q.D(2), r2)], [sc(kk, rk)]
def ord_f(j, ws, ts):                                     # coefficient j of f(U,KU)
    r = Z0
    for i in range(0, j+1):
        if i < len(ts) and j-i < len(ws): r = r+ts[i]*ws[j-i]
    return r*iev
def lists(U, top):
    us = U; vs = [u.K() for u in us]; ws = [us[i]-vs[i]*ia for i in range(len(us))]; ws[0] = ws[0]-one*(b*ia); ts = []
    for j in range(top+1):
        t = us[j] if j < len(us) else Z0
        for i in range(j+1):
            if i < len(us) and j-i < len(us): t = t-us[i]*us[j-i]
        ts.append(t)
    return ws, ts
def V(j, X, Y, a_):                                       # -(j-1) X_{j-1} + sum a_i Y_{j-i}
    r = Z0
    if 1 <= j <= len(X) and j != 1: r = r+X[j-1]*(-(j-1))
    for i in range(j+1):
        if i < len(a_) and j-i < len(Y): r = r+Y[j-i]*a_[i]
    return r
def E(j, U, U1, U2, a_, ws, ts):
    Vj1 = V(j-1, U, U1, a_) if j >= 1 else Z0
    r = Vj1*(-(j-1)+1) if j >= 1 and j != 2 else Z0
    for i in range(j+1):
        if i < len(a_): r = r+V(j-i, U1, U2, a_)*a_[i]
    if 0 <= j-2 < len(U2): r = r+U2[j-2]
    if j < len(U1): r = r+U1[j]*OM
    return r+ord_f(j, ws, ts)
P0, Q0v = fu.cut(2*N), fv.cut(2*N); kb = sc(kk); k2 = kb*kb; QQ = Q.D(2)*kb*2; EZ = [acb(0)]*TD
for j in range(1, J+1):
    ws, ts = lists(U+[Z0], j); rest = E(j, U+[Z0], U1+[Z0], U2+[Z0], aa+[Z0], ws, ts); r_, rest.r = rest.r, 0.
    def lin(x, xa): return x.D(2)*k2+x.D()*OM+P0*x+Q0v*x.K()+QQ*sc(xa)
    x, xa, its = refine(lambda x, xa: (rest+lin(x, xa), pcdot(x)), Z0, EZ, 90)
    g = rest+lin(x, xa); eta = (g.tot()+r_+sab(pcdot(x)))*UP
    # the operator at the exact Q instead of the finite one: difference applied to (x,xa), and inside the inverse through Zt2
    dq0 = (fuu+2*fuv)*r0*2*x.mn()+(2*k*rk+rk**2)*x.D(2).mn()+2*sab(xa)*(k*r2*1.01+rk*QQ.mn()/k)
    y = (eta+dq0)/(1-Zt2)*UP
    U.append(RB(x, al0*y)); U1.append(RB(x.D(), al1*y)); U2.append(RB(x.D(2), al2*y)); aa.append(sc(xa, alk*y))
    print("order %2d: a=%.15e (d/domega %.3e) +- %.1e  |Q_j|=%.3e +- %.1e  steps %d" % (j, float(xa[0].real), float(xa[1].real), alk*y, x.mn(), al0*y, its), flush=True)
# ---------- remainder orders J+1..3J+2
JX = J+7                                                  # orders J+1..J+6 by products, the others by products of norms
ws, ts = lists(U, JX-1); rem = [E(j, U, U1, U2, aa, ws, ts).tot() for j in range(J+1, JX)]
nu0, nu1, nu2, na = [x.tot() for x in U], [x.tot() for x in U1], [x.tot() for x in U2], [x.tot() for x in aa]; g_ = lambda l, i: l[i] if 0 <= i < len(l) else 0.
nw = [x.tot() for x in ws[:J+1]]; nt_ = [g_(nu0, j)+sum(g_(nu0, i)*g_(nu0, j-i) for i in range(j+1)) for j in range(2*J+1)]
nV = lambda j, X, Y: abs(j-1)*g_(X, j-1)+sum(g_(na, i)*g_(Y, j-i) for i in range(j+1))
for j in range(JX, 3*J+3): rem.append((abs(j-2)*nV(j-1, nu0, nu1)+sum(g_(na, i)*nV(j-i, nu1, nu2) for i in range(j+1))+g_(nu2, j-2)+34*sum(g_(nt_, i)*g_(nw, j-i) for i in range(j+1)))*UP)
print("remainder orders:", " ".join("%.1e" % x for x in rem[:6]), "...  at r=60 sum %.2e  r=20 %.2e" % (sum(x*60.**-(J+1+i) for i, x in enumerate(rem)), sum(x*20.**-(J+1+i) for i, x in enumerate(rem))))
chk = max(E(j, U, U1, U2, aa, ws, ts).tot()*60.**-j for j in range(0, J+1)); print("orders 0..J at r=60 (must be small): %.2e" % chk)
hs = lambda x: np.array([[[z.real.mid().str(40, radius=False), z.imag.mid().str(40, radius=False)] for z in (lambda c: c+[acb(0)]*(2*N+1-len(c)))(q.coeffs())] for q in x.cut(N).p])
np.savez(sys.argv[3], omega=om_s, DE=DE, J=J, N=N, nu=nu, Q=np.array([[cf(q, x.cut(N).n, N) for q in x.cut(N).p] for x in U]), Qs=np.array([hs(x) for x in U]), r0=[x.r for x in U], r1=[x.r for x in U1], r2=[x.r for x in U2],
         a=[[float((q.coeffs()+[acb(0)])[0].real) for q in x.p] for x in aa], as_=[[(q.coeffs()+[acb(0)])[0].real.mid().str(40, radius=False) for q in x.p] for x in aa], ra=[x.r for x in aa],
         n0=[x.tot() for x in U], n1=[x.tot() for x in U1], n2=[x.tot() for x in U2], rem=rem, pc=pc, A=[al0, al1, al2, alk, Zt2])
print("RESULT series %s +- %.0e: k radius %.1e, Q radius %.1e, OK" % (om_s, DE, rk, r0))

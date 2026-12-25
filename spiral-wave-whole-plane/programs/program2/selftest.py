"""Second program, self-tests of balls.py, s6_tail.py, s7_assembly.py (seconds, below 100 MB). usage: selftest.py SER.npz   (SER: output of s2_series.py for |omega-omega_c|<=DE, order 18)"""
import sys, numpy as np
from flint import arb, acb, acb_mat, ctx
from balls import *
import s6_tail as T, weight as wg
ctx.prec = 200; bad = 0; rng = np.random.default_rng(1)
def check(name, ok, info=""):
    global bad; bad += not ok; print("%-88s %s %s" % (name, "ok" if ok else "BAD", info), flush=True)
A = rng.normal(size=(50, 30))+1j*rng.normal(size=(50, 30)); s = np.linalg.svd(A)[1][0]; c = spec(A); check("certified norm: not below the largest singular value, not above it by 1e-8", s <= c <= s*(1+1e-8), "%.2e" % (c/s-1))
G = A.conj().T@A
try: accept(G, s*s*(1-1e-6), 0.); check("control: a bound of the norm that is too small by 5e-7 is refused", False)
except np.linalg.LinAlgError: check("control: a bound of the norm that is too small by 5e-7 is refused", True)
AM = lambda a: acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in a]); flo = lambda X: np.array([[complex(float(X[i, j].real.mid()), float(X[i, j].imag.mid())) for j in range(X.ncols())] for i in range(X.nrows())])
dist = lambda X, a: float(np.linalg.norm(flo(X-AM(a))))   # exact difference, then rounded
B = rng.normal(size=(30, 20))*(1+0j); P = Mat(A)@Mat(B); d = dist(AM(A)*AM(B), P.a); check("matrix product: true rounding error below the radius", d <= P.r, "%.1e <= %.1e" % (d, P.r))
x, y = rng.normal(size=81)+0j, rng.normal(size=61)+0j; q = Seq(x)*Seq(y); ex = [sum((arb(float(x[i].real))*arb(float(y[l-i].real)) for i in range(max(0, l-60), min(l, 80)+1)), arb(0)) for l in range(141)]
d = sum(abs(float((e-arb(float(z.real))).mid())) for e, z in zip(ex, q.x)); check("convolution: true rounding error below the radius", d <= q.r, "%.1e <= %.1e" % (d, q.r))
D = T.setup(sys.argv[1], 40); L_ = len(D.m)
for mu in (-.08+0j, 0j, -.08+16.5j, 47.97j):              # the bordered inverse and R against 200-bit arithmetic with the same matrices of doubles
    Me, w, al, R, Tj = T.node(D, mu, want=True); X = AM(Me).inv(); W = acb_mat([[X[i, j] for j in range(L_)] for i in range(L_)]); a = acb_mat([[X[L_, j] for j in range(L_)]]); d1, d2 = dist(W, w.a), dist(a, al.a); check("bordered inverse at mu=%s inside its radius" % mu, d1 <= w.r and d2 <= al.r, "%.1e <= %.1e, %.1e <= %.1e" % (d1, w.r, d2, al.r))
    ms = 1/(1-mu*mu); E = (D.Bh.a+np.diag(2*D.k*mu*D.dm+mu*mu))@R.a+ms*(D.bv.a+mu*D.nv.a)@D.ev.a-np.eye(L_); check("identity Bh(mu) R(mu) + m_s b e = 1", np.linalg.norm(E) < 1e-8, "%.1e" % np.linalg.norm(E))
mu = -.08+3j; h = 1e-3; v0, S0, th = T.node(D, mu); f = [T.node(D, mu+s*1j*h, want=True)[4] for s in (-1, 0, 1)]; d2 = [np.linalg.norm((f[0][i].a-2*f[1][i].a+f[2][i].a)/h**2, 2) for i in range(6)]; bnd = [2*S0[i]/.08**2 for i in range(6)]
check("second derivatives of the symbols below the Cauchy bound", all(a <= b for a, b in zip(d2, bnd)), " ".join("%.1e<=%.1e" % z for z in zip(d2, bnd)))
rs = [60., 77.7, 100., 120.]; Ie = lambda r: float(((arb(wg.PW-1).fac()/(2*arb(wg.KA)*arb(r))**wg.PW)*(1-(-(2*arb(wg.KA)*arb(r))).exp()*sum(((2*arb(wg.KA)*arb(r))**i/arb(i).fac() for i in range(wg.PW)), arb(0)))).mid())
CW = np.exp(2*wg.logW(60.))*60*Ie(60.); er = max(abs(wg.W(r)/np.sqrt(CW/Ie(r)/r)-1) for r in rs); check("weight: quadrature (s4, s5) against the closed formula in balls", er < 1e-11, "r<=120: %.1e" % er)
er = max(abs(wg.W(r)/np.sqrt(CW/Ie(r)/r)-1) for r in (150., 300., 1000., 2000.)); check("the same for r<=2000 (used in s4 only for the remainder of the series)", er < 5e-7, "%.1e" % er)
x, wq = np.polynomial.legendre.leggauss(40); P = np.array([np.polynomial.legendre.legval(x, [0]*n+[np.sqrt((2*n+1)/2)]) for n in range(10)]); C = np.sqrt((12*11*10*9))
r_ = []
for k in range(10, 16): w_ = x**k; r1 = w_-P.T@(P@(wq*w_)); r_.append(np.sqrt((wq*r1**2).sum())*C/np.sqrt((wq*(k*(k-1)*x**(k-2))**2).sum()))
check("projection on degree <=9: |w-Pw| <= |w''|/sqrt(12*11*10*9)", max(r_) <= 1, "largest quotient %.3f" % max(r_))
print("RESULT selftest", "PASS" if bad == 0 else "FAIL %d" % bad)

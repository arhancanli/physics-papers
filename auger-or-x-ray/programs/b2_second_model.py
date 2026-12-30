# b2: second model (program 2 of Section 8), written by an AI system that checked the paper with other methods than b1. Chebyshev propagation (no time-step error).
# Sectors: a, a2 (two levels of EQUAL symmetry) | chi(r) | chi'(r) excited ion | b off shell | beta (K photon) | beta' (photon, excited final ion) | chi x soft photon,
# logarithmic grid down to lam^2/4. Controls that must fail: C1 half the Auger rate; C2 own rate as line width; C3 off-shell level put ON the shell; C4 soft coupling not reduced with lam.
# usage: b2_second_model.py main | controls | soft
import os, sys, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp
from scipy.special import jv
from scipy.integrate import solve_ivp, quad
W0 = .375; CG, CG2 = .45, .30
u = lambda r: 1.2*r*np.exp(-1.2*r); u2 = lambda r: .5*r*(1-.3*r)*np.exp(-.6*r); up = lambda r: .4*r*np.exp(-.8*r)
def golden():      # energy-normalised regular solution at E = 1/4 of -f''/2 - f/sqrt(1+r^2)
    q = lambda r: 2*(.25+1/np.sqrt(1+r*r)); R = 4000.
    s = solve_ivp(lambda r, y: [y[1], -q(r)*y[0]], (0, R), [0, 1.], method="DOP853", rtol=1e-10, atol=1e-12, dense_output=True)
    f, fp = s.y[:, -1]; kr = np.sqrt(q(R)); amp = np.sqrt((f*f+(fp/kr)**2)*kr)      # f ~ amp kr^(-1/2) sin
    I = quad(lambda r: u(r)*s.sol(r)[0], 0, 60, limit=400)[0]
    return 2*np.pi*(2/np.pi)*(I/amp)**2
def build(lam, th, Tl, dr, soft=0., nk=48, onshell=False, scaled=True):
    t = Tl/lam**2; k = np.sqrt(.5); n = int((k*t*1.12+60)/dr); r = dr*np.arange(1, n+1); g = np.sqrt(th)*lam
    dw = 2*np.pi/(1.2*t); om = np.arange(.18, .57, dw); M = len(om)
    kin = lambda V: sp.diags([np.full(n-1, -.5/dr**2), 1/dr**2+V, np.full(n-1, -.5/dr**2)], [-1, 0, 1])
    V = -(1-2*lam)/np.sqrt(1+r*r)-.25; s = np.sqrt(dr); col = lambda v: sp.csr_matrix(np.asarray(v).reshape(-1, 1)); one = lambda x: sp.csr_matrix([[float(x)]])
    sz = [1, 1, n, n, 1, M, M]; B = {}
    B[0, 0] = one(.3*lam); B[1, 1] = one(.75*lam); B[2, 2] = kin(V+lam*np.exp(-r)); B[3, 3] = kin(V+.9); B[4, 4] = one(0. if onshell else .55)
    B[5, 5] = sp.diags(om-W0+.2*lam); B[6, 6] = sp.diags(om-W0+.25)
    B[2, 0] = lam*s*col(u(r)); B[2, 1] = lam*s*col(u2(r)); B[3, 0] = lam*s*col(up(r)); B[4, 0] = one(.4*lam); B[3, 2] = lam*sp.diags(.3+1/(1+r)**2); B[4, 2] = lam*s*col(np.exp(-r)).T
    ph = np.sqrt(om*dw); B[5, 0] = g*CG*col(ph); B[5, 1] = g*CG2*col(ph); B[5, 4] = .4*g*col(ph); B[6, 5] = .3*lam*sp.identity(M)
    if soft:
        lo = lam**2/4; ed = np.geomspace(lo, 1, nk+1); ok = np.sqrt(ed[1:]*ed[:-1]); dk = np.diff(ed); S = (g if scaled else .4)*soft*np.sqrt(ok*dk)
        P = sp.diags([np.full(n-1, .5j/dr), np.full(n-1, -.5j/dr)], [-1, 1])
        for j in range(nk):
            i = 7+j; sz.append(n); B[i, i] = kin(V+lam*np.exp(-r)+ok[j]); B[i, 2] = S[j]*P
    c = np.cumsum([0]+sz); R, C, D = [], [], []
    for (i, j), X in B.items():
        X = X.tocoo(); R.append(X.row+c[i]); C.append(X.col+c[j]); D.append(X.data)
        if i != j: R.append(X.col+c[j]); C.append(X.row+c[i]); D.append(np.conj(X.data))
    H = sp.csr_matrix((np.concatenate(D), (np.concatenate(R), np.concatenate(C))), shape=(c[-1], c[-1]))
    return H, c, r, om, dw, t
def prop(H, psi, t):
    d0 = H.diagonal().real; rad = np.asarray(abs(H).sum(axis=1)).ravel()-abs(d0); lo, hi = (d0-rad).min(), (d0+rad).max()
    c, d = (lo+hi)/2, (hi-lo)/2*1.001; z = d*t; K = int(z+12*z**(1/3)+40); J = jv(np.arange(K+1), z)
    A = (H-c*sp.identity(H.shape[0], format="csr"))/d; A = A.tocsr(); p0 = psi.astype(complex); p1 = A@p0; f = -1j; out = J[0]*p0+2*f*J[1]*p1
    for m in range(2, K+1):
        p0, p1 = p1, 2*(A@p1)-p0; f *= -1j; out += 2*f*J[m]*p1
    return np.exp(-1j*c*t)*out
GA1 = golden(); GR1 = 2*np.pi*CG**2*W0
def go(lam, th, Tl, dr=.25, line=True, tag="", GAw=None, **kw):
    H, c, r, om, dw, t = build(lam, th, Tl, dr, **kw); psi = np.zeros(c[-1], complex); psi[0] = 1.; psi = prop(H, psi, t); p = abs(psi)**2
    GA, GR = (GAw or GA1), th*GR1; G = GA+GR; D = 1-np.exp(-G*Tl); far = r > lam**-.5
    el = p[c[2]:c[3]][far].sum()+p[c[3]:c[4]][far].sum(); sof = 0.
    for i in range(7, len(c)-1): q = p[c[i]:c[i+1]]; el += q[far].sum(); sof += q.sum()
    ph = p[c[5]:c[7]].sum(); dev = max(abs(p[0]-np.exp(-G*Tl)), abs(el-GA/G*D), abs(ph-GR/G*D)); s = ""
    if line:       # photon line: best shift, L1 distance to the formula of Theorem 2(c) with full width G, and with the own rate only (C2)
        x = (om-W0)/lam**2; dens = p[c[5]:c[6]]/(dw/lam**2)
        def dist(w):
            best = 9.
            for x0 in np.linspace((.3-.2)/lam-4, (.3-.2)/lam+4, 321):
                y = x-x0; th_ = GR/(2*np.pi)*abs(np.exp(-w*Tl/2)-np.exp(-1j*y*Tl))**2/(y*y+w*w/4); best = min(best, abs(dens-th_).sum()*dw/lam**2)
            return best/(GR/G*D)
        s = " | line L1/weight: full width %.3f, own rate only (C2) %.3f" % (dist(G), dist(GR))
    print("%-22s lam=%.3f T=%.1f dim=%d | stays %.4f (%.4f) electron %.4f (%.4f) X-ray %.4f (%.4f) a2 %.4f soft %.4f norm %.8f | dev %.4f%s" % (tag, lam, Tl, c[-1], p[0], np.exp(-G*Tl), el, GA/G*D, ph, GR/G*D, p[1], sof, p.sum(), dev, s), flush=True)
    return el, ph, sof, dev
t0 = time.time(); print("own golden rule: Gamma_A=%.6f Gamma_R=%.6f" % (GA1, GR1), flush=True)
part = sys.argv[1]      # main | controls | soft: three short runs instead of one
if part == "main":
  for lam in (.2, .1, .05, .025): go(lam, .8, 2., tag="MAIN")
if part == "controls":
  for lam in (.1, .05, .025): go(lam, .8, 2., tag="C1 half Gamma_A", GAw=GA1/2, line=False)
if part == "controls":
  for lam in (.1, .05, .025): go(lam, .8, 2., tag="C3 level on shell", onshell=True, line=False)
for cs, nm, sc in () if part != "soft" else ((np.sqrt(2/(3*np.pi)), "SOFT natural", True), (1., "C4 soft unscaled 0.4", False)):
    for lam in (.2, .1, .06):
        a = go(lam, .8, 1.5, dr=.35, line=False, tag=nm+" off"); b = go(lam, .8, 1.5, dr=.35, line=False, tag=nm, soft=cs, scaled=sc)
        print("     change electron %+.4f X-ray %+.4f | soft weight/(lam^2 * electron) %.3f  log(4/lam^2) %.2f" % (b[0]-a[0], b[1]-a[1], b[2]/(lam**2*b[0]), np.log(4/lam**2)), flush=True)
rss(250); print("RESULT b2 %s done" % part)

"""Second program, part 6: assembly. All norms: |g|^2 = int mean_theta |g|^2 W^2 r dr (norm of L2(R^2) divided by sqrt(2 pi)); for r<R1 the weight is replaced by W_j=W(middle of the cell) (norm of Y).
A g = A_c(g1-g_c)+A_t g2+Gamma g3: g1=1_{r<R1}g; g2, g3: r>R1 with |m|<=M, |m|>M; g_c=[Lap,chi](R*g2+Phi phi), chi cubic step on [RA,R1].
Every integral is bounded by an upper sum (monotone factors taken at the right or left end of each cell, Lipschitz bounds for the others) plus an analytic bound of the rest beyond RE; the special function of the
weight is evaluated with balls; all other operations are sums, products, quotients of doubles without cancellation (relative error < 1e-11), every bound is enlarged by the factor UP=1+1e-9.
usage: s7_assembly.py SER RES CORE TAIL SOL [D0]   (D0: half width of the interval of omega to be proved, 3e-10)"""
import sys, numpy as np
from flint import arb, ctx
import weight as wg
from balls import UP, U
ctx.prec = 400; KA, PW, L60 = wg.KA, wg.PW, float(wg.L60); fail = []; ser, res, core, tail, sol = (np.load(f) for f in sys.argv[1:6]); D0 = float(sys.argv[6]) if len(sys.argv) > 6 else 3e-10
def need(c, t):
    if not c: fail.append(t); print("NOT SATISFIED:", t)
om, sg = float(ser["omega"]), 5.42; DE = float(res["DE"]); M, LP, R1, R2, qlo, qhi, mlo, nlo, C0, CS, CD = (float(x) for x in core["par"]); M = int(M); RA, RE, h = 60., 5000., .5; J, TD = int(ser["J"]), ser["a"].shape[1]
need(bool(core["ok"]) and bool(tail["ok"]) and int(tail["M"]) == M and R1 == 100 and DE >= D0, "core and tail certificates")
# ---- weight: W(r)^2 r = C/I(r) for r>=60, I(r)=int_0^1 s^(p-1) e^(-2 kappa r s) ds = (p-1)! x^-p (1-e^-x sum_{i<p} x^i/i!), x=2 kappa r; exact elementary formula below 60
def Iex(r):
    x = 2*arb(KA)*arb(float(r)); s = t = arb(1)
    for i in range(1, PW): t = t*x/i; s += t
    return float((arb(PW-1).fac()/x**PW*(1-(-x).exp()*s)).mid())
def flow(r): r_ = 1+L60/.03; return 0. if r <= 1 else (.015*(r-1)**2 if r <= r_ else .5*L60**2/.03+L60*(r-r_))
CW = np.exp(2*flow(RA))*RA*Iex(RA); W2r = lambda r: np.array([CW/Iex(x) for x in np.atleast_1d(r)])                 # W^2 r for r>=60
ellf = lambda r: np.array([0. if x <= 1 else (min(.03*(x-1), L60) if x <= RA else wg.ell_inf(x)) for x in r]); L = KA                 # (log W)'<=kappa everywhere: kappa E[s]-1/(2r) with E[s]<1
gr = np.arange(1, R2+1.01, .05); l12 = (ellf(gr).max()+.03*.025+1e-6)*UP                    # sup of (log W)' for r<=R2+1: slope <= .03 (|2 kappa^2 Var s|+1/(2r^2)<=.0034 beyond 60)
lh = np.exp(l12*h/2)*UP
# ---- ranges of f_u, f_v and of u, v for omega_c: core program r<=R2, tail program r>=R2; change of everything with omega, |omega-omega_c|<=DE
lo, hi, fv = core["rng"]; lo2, hi2, fv2 = tail["rng"]; lo, hi, fv = min(lo, lo2), max(hi, hi2), max(fv, fv2); mq = np.arange(-int(ser["N"]), int(ser["N"])+1); e_ = DE**np.arange(TD); pw = RA**-np.arange(J+1.)
c1 = lambda A: np.abs(A).sum(-1); two = lambda A: np.sqrt((np.abs(A)**2).sum(-1))
nb = sol["b1"].shape[1]; et = np.diff(sol["nodes"])/2; sb = np.array([4*np.sqrt((2*n+1)/2)/((2*n+1)*(2*n-1.)) for n in range(2, nb+2)]); y1, b1, d1 = sol["y1"], sol["b1"], sol["d1"]
S1 = max((c1(y1[:-1, 0])+c1(y1[1:, 0])+.3*et*(c1(y1[:-1, 1])+c1(y1[1:, 1]))+(c1(b1)*sb).sum(1)).max(), float((np.abs(d1)*np.sqrt(2*(np.abs(sol["m"])[:, None]+2*np.arange(d1.shape[1])+1.))).sum()))*UP
Qv = np.array([sum(c1(ser["Q"][j, t])*DE**(t-1) for t in range(1, TD)) for j in range(J+1)]); dU = max(DE*S1, DE*(Qv@pw))+sum(ser["r0"]*pw)+1e-12                         # change of u at fixed gauge angle; second order in e beyond 59: in Qv
dV = dU+DE*1.5; dfu, dfv = (170*dU+46*dV)*UP, 46*dU*UP                                                                    # |f_uu|<=168.4, |f_uv|<=45.9 for u,v in [-.05,1.05]; |dK/domega|<=2/omega on bounded functions, |u|<=1.02
av = np.array([sum(abs(ser["a"][j, t])*DE**t for t in range(1, TD))+ser["ra"][j]+2*U*abs(ser["a"][j, 0]) for j in range(J+1)]); aj = np.abs(ser["a"][:, 0])+av
ur = [min(core["ur"][0], tail["ur"][0])-dV, max(core["ur"][1], tail["ur"][1])+dV]; need(ur[0] > -.05 and ur[1] < 1.05, "range of u,v")
F1, F2 = (max(hi+sg, -(lo+sg))+dfu)*UP, (fv+dfv)*UP
# ---- Lemma 1: Gamma=(Lap+omega d_theta-sigma)^-1 on functions orthogonal to the test polynomials (|m|<=M) or with |m|>M
def G0(m): return UP/np.hypot(sg, om*m)
def G1(m): t = G0(m); return (np.sqrt(t-sg*t*t) if t <= 1/(2*sg) else np.sqrt(1/(4*sg)))*UP
eta, n, npz = h/2, 10, 13
def orth(m): g, d = G0(m), G1(m); N = m+2*(npz-1); return min(np.hypot(eta**2/np.sqrt((n+2)*(n+1)*n*(n-1))*(1+d+g/4), (1+2*d+m*m*g)/(N*(N+2))), g)*UP       # cells and unit disc
pt = lambda m: (2*L*G1(m)+(2*(.03+.03)+L*L+.06)*G0(m))*UP                                         # weight: 2 l d_r and l^2, l', l/r with l'<=.03, l/r<=.03
gam = np.array([(orth(m)+(lh-1)*G0(m))/(1-pt(m)) if m <= M else lh*G0(m)/(1-pt(m)) for m in range(M+2)])*UP; kp = np.array([1/np.hypot(1, om*m) for m in range(M+2)])*UP
comb = lambda g: min(np.sqrt(max((1+t)*(F1*x)**2+(1+1/t)*(F2*x*k)**2 for x, k in zip(g, kp))) for t in np.geomspace(1e-3, 1, 60))*UP; dc = (comb(gam)*lh+DE)*UP; dM = ((F1+F2*kp[-1])*G0(M+1)/(1-pt(M+1))*lh+DE)*UP
# ---- core: error of the certificate, change of the potentials: interpolation, linearized gauge for r>60, omega
e1, e2, e3, l1p, l1q = (float(x) for x in core["err"][:5]); cells = np.arange(RA, R2, h); gph = sum(h**3/8*sum(aj[j]*j*(j+1)*r**(-j-2.) for j in range(1, J+1)) for r in cells)
gdr = sum(av[j]*((R2-RA) if j == 0 else (np.log(R2/RA) if j == 1 else (RA**(1.-j)-R2**(1.-j))/(j-1))) for j in range(J+1))        # change of the phase with omega on 60<r<120
ec = (e1+e2+e3+(gph+gdr)*(l1p+l1q)*1.01+dfu+dfv+F2*DE*(M+1)+DE*M+1e-9)*UP; qe = (qhi+ec*C0)*UP; qc = np.hypot(qe, dc)*UP
# ---- tail: cut-off and neutral part
b = {k: float(v) for k, v in zip([str(s) for s in tail["names"]], tail["best"])}; en, far = float(tail["en"]), tail["far"]; K = 1000; r_ = np.linspace(RA, R1, K+1); st = (R1-RA)/K; t = (r_-RA)/(R1-RA); ch = 3*t**2-2*t**3
x = [1.]+[max((ch/r_**j).max()+st/2*(.0375*RA**-j+j*RA**(-j-1.)), R1**-j)*UP for j in (1, 2, 3)]; qT0 = max(np.hypot(b["T0lo"]+x[1]*b["T1lo"]+x[2]*b["T2lo"], b["T0hi"]+x[1]*b["T1hi"]+x[2]*b["T2hi"])+x[3]*b["T3"], sum(a*z for a, z in zip(far, x)))*UP
rr = np.r_[np.arange(R1, 200, .02), np.geomspace(200, RE, 6001)]; dr = np.diff(rr); wi = 1/W2r(rr)*UP; E = np.exp(-(rr-R1)); a0, b0, c0 = (wi[:-1]*dr).sum(), (wi[:-1]*dr*E[1:]).sum(), (wi[:-1]*dr*E[1:]**2).sum(); c00 = (wi[:-1]*dr*E[:-1]**2).sum()
rest = wi[-1]*RE/23*1.0001                                 # int_RE^oo 1/(W^2 r): r^24/(W^2 r) increases to a limit reached at RE up to 1e-300
s_ = np.exp(r_-R1); I1 = np.sqrt(a0-s_*b0+s_*s_*c0/4+rest)*UP; I2 = s_/2*np.sqrt(c00+wi[-1])*UP                             # phi(r) and phi'(r) for RA<=r<=R1 per |e||g2|: kernels 1-exp(-(rho-r))/2, exp(-(rho-r))/2
jj = np.arange(J+1.); QQ = ser["Q"][:, 0]; P_ = 1j*mq*QQ; N2 = np.array([two(mq**2*QQ[j]) for j in range(J+1)]); NP = two(P_); a_ = ser["a"][:, 0]
nD = 2*J+2; Vd = np.zeros((nD, len(mq)), complex)          # Phi=d_psi U: coefficients P_[j]; D Phi: Vd[j]
for j in range(nD):
    for i in range(max(0, j-J), min(j, J)+1): Vd[j] += a_[i]*(-mq**2*QQ[j-i])
    if 1 <= j <= J+1: Vd[j] -= (j-1)*P_[j-1]
NV = two(Vd); pD = RA**-np.arange(float(nD)); vQ = lambda p: np.array([sum(two(mq**p*ser["Q"][j, t])*DE**t for t in range(1, TD)) for j in range(J+1)])
v1, v2 = (vQ(1)+ser["r1"])@pw, (vQ(2)+ser["r2"])@pw; A0 = aj@pw; dP = (v1+1e-12)*UP; dD = (v2*A0+(av@pw)*((N2+ser["r2"])@pw)+((jj*pw/RA)@(vQ(1)+ser["r1"]))+1e-12)*UP     # change of Phi, D Phi with omega, radii, rounding
P0, D_ = (NP@pw+dP)*UP, (NV@pD+dD)*UP; LP_, LD = (jj*pw/RA)@NP+1e-9, (np.arange(nD)*pD/RA)@NV+1e-9; cm1, cm2, cm3 = 1.5/(R1-RA), 6/(R1-RA)**2, 12/(R1-RA)**3
rm = (r_[:-1]+r_[1:])/2; tm = (rm-RA)/(R1-RA); k1, k2 = 6*tm*(1-tm)/(R1-RA), 6*(1-2*tm)/(R1-RA)**2; pr = rm[:, None]**-jj[None]; pd_ = rm[:, None]**-np.arange(float(nD))[None]
f = two((2*k1[:, None]*pd_)@Vd+((k2+k1/rm)[:, None]*pr)@P_)+st/2*(2*cm2*D_+2*cm1*LD+(cm3+cm2/RA+cm1/RA**2)*P0+(cm2+cm1/RA)*LP_)+2*cm1*dD+(cm2+cm1/RA)*dP; w2 = W2r(r_)*UP
gn = en*np.sqrt((st*w2[1:]*(I1[:-1]*f+2*(k1+st/2*cm2)*I2[1:]*P0)**2).sum())*lh*UP                                            # neutral part of g_c
ds = float(aj[1:]@pw[1:]); greg = (2*cm1*(b["DR"]+ds*b["dR"])+(cm2+cm1/RA)*b["R"])*lh*UP                                     # regular part: sum of the suprema of the two terms
ph2 = np.r_[np.cumsum((wi[:-1]*dr)[::-1])[::-1], 0]+rest+wi*.25/1.76; Wn = np.sqrt(W2r(rr)/rr)*UP; rem = ser["rem"]; sF = lambda r: 7.6*sum(rem[i]*r**-(J+1.+i) for i in range(len(rem)))       # |phi(r)|^2 for r>=R1; |d_psi F(U)|
smallF = en*np.sqrt((st*w2[1:]*(I1[:-1]*sF(r_[:-1]))**2).sum()+(dr*W2r(rr)[1:]*ph2[:-1]*sF(rr[:-1])**2).sum()+W2r([RE])[0]*ph2[0]*sF(RE)**2*RE)*UP
d2a = float((av*jj*pw/RA).sum()); dom = (2*(av@pw)*M*b["muR"]+(d2a+(av@pw)/RA+DE)*b["dR"]+(2*A0+(av@pw))*(av@pw)*b["d2R"]+(dfu+dfv+F2*DE*(M+1))*b["R"]+1.02*en*(2*dD+dP/RA+dP))*UP    # change of the symbols with omega
qT = (qT0+float(tail["rest60"])+dom+smallF)*lh*UP; G2 = (gn+greg)*UP; q2 = (qT+qc*G2)*UP; q = np.sqrt(qc**2+q2**2+dM**2)*UP; beta = UP/(1-q); need(q < 1, "q<1")
print("ranges f_u [%.3f, %.3f] |f_v|<=%.3f, u,v in [%.4f, %.4f]; delta_1 %.4f delta_M %.4f; change of the potentials %.1e; q_c %.4f; q_T %.4f (omega %.1e, remainder %.1e); g_c: neutral %.4f regular %.4f; q_2 %.4f" % (lo, hi, fv, *ur, dc, dM, ec, qc, qT, dom, smallF, gn, greg, q2))
# ---- bounds of A: |W^{1/2} z| <= D1 |h|, gradient, sup norm, nonlinear constant
Dneu = en*P0*np.sqrt((st*(w2[1:]/np.sqrt(w2[:-1]/r_[:-1]))*(np.minimum(1, ch[1:]+1e-12)*I1[:-1])**2).sum()+(dr*Wn[1:]*rr[1:]*ph2[:-1]).sum()+RE**2/Wn[-1]*(1/23+.15)/9.5*1.001)*UP; W60 = np.sqrt(w2[0]/RA)
D1 = (np.sqrt(1+G2**2)*(CD*np.exp(l12*h/4)+gam.max()*lh)+Dneu+b["R"]/np.sqrt(W60)*UP+gam[-1])*UP; ss = CS*np.sqrt(1+G2**2)*UP
Dg = np.sqrt(D1*(ss+(1+q)*lh)+(KA**2/4+max(hi, 0)+dfu+F2)*D1**2)*UP; K2 = np.sqrt(np.pi)*D1*Dg*UP; uu, uv = 5.05/.03/2, 1.1/(.8*.03); K0 = (uu+uv)*K2*1.01*lh*UP
zinf = np.sqrt(2*np.pi/(8*sg))*(ss+1+q+(F1+F2)*D1)*UP     # |z|_oo <= (8 sigma)^{-1/2} |(Lap+omega d_theta-sigma)z|
print("q=%.4f beta=%.3f |s|<=%.2f|h| |W^.5 z|<=%.2f|h| (neutral part %.2f) |grad|<=%.1f|h| K0=%.3e" % (q, beta, ss, D1, Dneu, Dg, K0))
r0, r1, b2, s0, s1 = (float(res[k]) for k in ("r0", "r1", "b2", "s0", "s1")); rho = lambda e: (r0+e*r1+e*e*b2)*lh*(1+1e-6); full = rho(DE); thr = 1/(4*K0*beta**2)
need(4*K0*beta**2*full < 1, "contraction on the whole interval"); need(2*zinf*2*beta*full*(33.4+41.7)*2 < .01*(uu+uv), "cubic terms")
err = lambda e: ss*beta*rho(e)*(1+4*K0*beta**2*rho(e))*UP; print("residual %.3e (whole interval %.3e), threshold %.3e" % (r0*lh, full, thr))
need(s1*D0-abs(s0) > err(D0)*UP, "sign change of s at the ends of the interval"); best = next((d for d in np.geomspace(1e-11, DE, 2000) if s1*d-abs(s0) > err(d)*1.0001), 0)
print("sign of s: s(omega_c -+ %.1e) = %.4e, %.4e with error <= %.3e; smallest possible half width %.3e" % (D0, s0-s1*D0, s0+s1*D0, err(D0), best))
q1 = abs(ser["Q"][0, 0][mq == 1][0]); need(q1 > 1e-3 and ser["r0"][0] < 1e-6, "minimal period 2 pi"); k0, dk = float(ser["a"][0, 0]), float(av[0])*D0/DE*1.01+1e-15
print("RESULT assembly2 %s: q=%.4f, zero of s for some omega in %s +- %.1e, k in [%.13f, %.13f], wave length in [%.9f, %.9f], log coefficient %.9f, |Q_1|=%.4f" % ("PASS" if not fail else "FAIL", q, str(ser["omega"]), D0, k0-dk, k0+dk, 2*np.pi/(k0+dk), 2*np.pi/(k0-dk), ser["a"][1, 0], q1))

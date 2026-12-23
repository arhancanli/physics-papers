"""Constants of Section 7, search of the parameters (Theorem 1.2 and Section 7; density parameter 1/4 <= rho <= 3/4, nine values of U).
All constants of the chain; mpmath, 60 digits.  Finds the parameters and prints every inequality as  left <= right.   python lambda0_a.py [N]"""
import json, sys, os
from mpmath import mp, mpf, sqrt, log, log10, pi, ceil, quad, besseli, exp, inf
mp.dps=60; HERE=os.path.dirname(os.path.abspath(__file__))
P10=lambda x: mpf(10)**x
# ---- Table 1 of the paper: U, g, -e44, -e22, -e24, -X, alpha_*, J'
TAB=[("1/2",.00299,2.3038,.4978,83.3026,82.8012,1.00366,74.184),("1",.00898,1.2863,.4922,27.7304,27.2248,1.00477,24.449),("3/2",.01474,.9319,.4845,16.7410,16.2292,1.00409,14.553),
("2",.01853,.7438,.4758,13.0802,12.5606,1.00242,11.223),("5/2",.01966,.6235,.4667,11.9969,11.4684,1.00049,10.205),("3",.01812,.5384,.4577,12.5634,12.0251,.99889,10.663),
("7/2",.01424,.4744,.4491,15.3208,14.7723,.99805,13.075),("4",.00847,.4242,.4410,24.5041,23.9449,.99825,21.203),("9/2",.00130,.3838,.4334,150.0973,149.5271,.99964,132.809)]
def reduction(row):
    U,g,e44,e22,e24,X,al,J=row[0],*map(lambda v:mpf(str(v)),row[1:]); e44,e22,e24=-e44,-e22,-e24
    u=e24-e44; V0=e44+e22-2*e24; r1=sqrt(u*u+8*X*X); r2=sqrt((u+V0)**2+8*X*X)
    Em=[mpf(0),(3*u-r1)/2,(5*u+V0-r2)/2,4*u+2*V0]                   # lowest levels, m=0..3 pairs
    mu=Em[1]-Em[2]                                                   # k_B = h_B + (e1-e2) m - (2 e1 - e2): levels of m pairs in units lambda^4
    lev=lambda E,m: E+mu*m-(2*Em[1]-Em[2])
    ex1=[(3*u+r1)/2,u]; ex2=[(5*u+V0+r2)/2,3*u+V0]                   # the other levels with one and two pairs
    low=min([lev(Em[0],0),lev(Em[3],3)]+[lev(E,1) for E in ex1]+[lev(E,2) for E in ex2])
    al2=al+mpf("1e-3"); tau=4*(1+2*al2)                              # |t_b|, three contacts, each two bonds x two spins
    phi=6*(1+2*al2**2)*max(abs(e24)+X,abs(e44),abs(e22))*mpf("1.001")   # sup_B sum_{X ni B} of the order-6 family
    sig=phi/low; C3=12*sig*phi; sig1=C3/low; phi2=6*13*tau**2/g**2         # phi2 lambda^8: correction of the two-block term
    C10=mpf("1.01")*(54*sig**2*phi+15*sig1*phi+24*phi2*phi/low)                   # last term: commutators of the two-block term with its correction
    chi4=mpf("2.01")*C10/J                                           # chi <= chi4 lambda^4
    eta2=mpf("1.01")*(phi2+C3)/J                # eta <= eta2 lambda^2
    return dict(U=U,low=low,phi=phi,C3=C3,C10=C10,chi4=chi4,eta2=eta2,tau=tau,g=g)
RED=[reduction(r) for r in TAB]
chi4=max(r["chi4"] for r in RED); eta2=max(r["eta2"] for r in RED)
print("reduction: worst chi/lambda^4 = 10^%.2f, worst eta/lambda^2 = 10^%.2f"%(log10(chi4),log10(eta2)))
for r in RED: print("  U=%-4s third level %.2f lambda^4, phi %.0f, C3 %.2e, C10 %.2e, chi/lambda^4 %.2e, eta/lambda^2 %.2e"%(r["U"],r["low"],r["phi"],r["C3"],r["C10"],r["chi4"],r["eta2"]))
# ---- certificate boxes with f=2r in [1/2,1]
BOX=json.load(open(HERE+"/boxes_a_all.json"))["d3-half"]; rows=[]
for (f1,f2,y1,y2,neg),(sc,e,l,nu) in BOX:
    if f2<=0.4999: continue
    f1=max(mpf(f1),mpf("0.4999")); f2=mpf(f2); lo=f1**(mpf(2)/3) if sc else mpf(1); hi=f2**(mpf(2)/3) if sc else mpf(1)
    etlo,ethi,kalo,kahi=mpf(e)*lo,mpf(e)*hi,mpf(l)*lo,mpf(l)*hi; r=f2/2; G=max(rr*(1-rr)+mpf(y2)*rr*rr for rr in (f1/2,f2/2)); z=1-f1
    M9=12*G+24*G*G+6*z*(z+mpf(nu)*r+mpf(y2)*r/mpf(nu)); rows.append((etlo,ethi,kalo,kahi,M9,z))
etlo=min(r[0] for r in rows); kahi=max(r[3] for r in rows); kalo=min(r[2] for r in rows); M9=max(r[4] for r in rows)
Kbase=max((r[1]+mpf("1e-4"))*r[4]/r[2] for r in rows)                 # sup ((eta-omega)_+ + eps1) M/kappa
M9k=max(r[4]/r[2] for r in rows); ratio=max(sqrt((r[1]+mpf("1e-4"))*r[4]/r[2]/6)/r[0] for r in rows)
Mm=M9+6; Mmin=12*mpf("0.24995")*(1-mpf("0.24995")); z=mpf("0.5001")
print("certificate: %d boxes, eta >= %.4f, kappa in [%.4f, %.4f], M <= %.2f, K = %.1f"%(len(rows),etlo,kalo,kahi,M9,Kbase))
bes=lambda t: exp(-t/2)*besseli(0,t/2) if t<4000 else (1+1/(4*t)+mpf(9)/(32*t*t))/sqrt(pi*t)
Iw=quad(lambda v: 2*bes(v*v)**3,[0,1,3,10,30,100,1000,mpf(10)**5])/sqrt(pi)+mpf(2)/mpf(10)**5; print("mean of w^(-1/2) = %.6f (bound used: 1)"%Iw); assert Iw<1
# ---- budgets, in units of the occupation (total available (0.0903-0.0801)*r(1-r))
total=(mpf("0.0903")-mpf("0.0801"))*mpf("0.24995")*(1-mpf("0.24995")); print("available margin %.3e"%total)
B_shell,B_eps,B_err,B_corner=[total*mpf(v) for v in ("0.55","0.35","0.05","0.05")]
def shells():                                                         # A_d <= cs d + ct e_t^(1/4) d^(-1/2)
    BX=mpf("4.01"); D2=128*BX**2; first=mpf("6.01")*D2*mpf("2.61")**3; m3=mpf(1)/8              # sum_k |[X,[X,k]]| <= first d^-3
    xh=mpf("0.502")                                                                             # |X| <= xh d^-3
    gain=(4*2*mpf("0.694")**2*mpf("0.333")*mpf("0.694")*mpf("0.999")/64)/36                     # Re Omega(X J_v) >= gain d^-5 A^2
    a1=first/(16*xh**2); a2=2*D2*m3/(16*xh**2); a3=m3; a4=8*mpf("2.62")**3                      # sin z/2 gain/xh d^-2 A^2 <= a1 d^3 + a2 z d^3 + a3 z^2 d^-3 + a4 d^-3 (loss+2chi)
    pre=2*xh/(gain*mpf("0.84")); z0=sqrt(a1/a3); cs=sqrt(pre*(2*sqrt(a1*a3)*mpf("1.01"))); y=sqrt(a4/a3); ct=sqrt(pre*2*sqrt(a3*a4)*mpf("1.01"))
    return cs,ct,z0,y
cs,ct,z0,ysh=shells(); print("shells: A_d <= %.1f d + %.1f e_t^(1/4) d^(-1/2), twist angle z = max(%.0f d^3, %.1f e_t^(1/2))"%(cs,ct,z0,ysh))
D=B_shell/cs/mpf("1.01"); Dw=D/mpf("1.001"); eps1=B_eps/ratio
print("cut-off D = %.3e, eps1 = %.3e"%(D,eps1)); assert eps1<mpf("1e-4")
w0=eps1/2*Dw**2; K=Kbase; b0=2/Mmin*sqrt(K/6); g1=1/(4*sqrt(mpf("1.5")))
Ga1=g1*2*sqrt(K); Ga0=g1*(2/Mmin*sqrt(K)+sqrt(M9k/eps1)/3); G1=2*Ga1/Mmin; G0=2*Ga0/Mmin+4*sqrt(K/6)/Mmin**2     # |grad B| <= G1/W + G0
c=12*sqrt(K/6)
def condJ(n):
    E1=mpf("4.73")/n; E2=mpf("22.3")/n**2; s3=sqrt(mpf("3.01")); GB0=G1/w0+G0
    return (4*G1*(c/Dw+4*z)*E1+G0*E1*s3*(c+4*z*s3)+2*GB0*E2*(c+4*z*s3))/(eps1/kahi)
n=mpf(1)
while condJ(n)>1: n*=mpf("1.1")
n=ceil(n); l=2*n; b1=mpf("2.001")*b0; assert 90/(n**2*w0)<mpf("1e-3"); assert G1/w0*90/n**2<mpf("1e-3")*4*G1
print("kernel degree n = %.2e, sup |sin p| B <= %.2f, gradient constants %.1f/W + %.0f"%(n,b1,G1,G0))
GB0=G1/w0+G0; Bm=b0/sqrt(w0); s3=sqrt(mpf("3.01"))
def werr(m):
    E1=mpf("10.95")/m; E2=mpf("119.5")/m**2
    F2=(((mpf("2.83")*Mm+9)*b1**2+mpf("1.5")*Mm*mpf("1.23")*16*G1*b1*mpf("1.002"))/sqrt(w0)+mpf("1.5")*Mm*mpf("1.23")*b1*G0*s3)/2
    Lh=((Mm+6)*Bm**mpf("1.5")+mpf("1.5")*Mm*sqrt(s3*b1)*GB0)/2
    e2=48*(F2*E1+sqrt(b1)*w0**(-mpf(1)/4)*Lh*2*E2)
    db=(2*b1+24*G1*mpf("1.002"))/sqrt(w0)+mpf("1.5")*s3*G0; dbg=2*(Bm+s3*GB0)/sqrt(w0)
    e1=6*z*(2*b1*E1+2*(db*E1+dbg*E2)); e3=3*(1+z)*(2*b1**2*2*s3*E1+2*Mm*b1*(db*E1+dbg*E2))
    GL=2*2*s3/Mmin+2/sqrt(w0)+mpf("0.58")/eps1; rho=log(mpf("33.9"))/GL; e4=12*b1*(4*m)**2*4*m**-7*(pi*sqrt(mpf(3))/rho)**8
    return e1,e2,e3,e4
tol=B_err*etlo/(kahi/4)
m=mpf(10)**10
while sum(werr(m))>tol/2 or m<100*l: m*=mpf("1.1")
m=ceil(m); print("window m = %.2e, smearing errors %.2e of %.2e"%(m,sum(werr(m)),tol/2))
S=4*m+2*(l+1)+8; Y=m**3/64; B1=(2*l+3)**mpf("1.5")*b1; x=m**3*B1; Dt=mpf("6.01")*128*B1**2*(S+1)**3
s=tol/8/(3*mpf("2.1")*x*Dt/Y); assert s*x<mpf("0.25")
et_need=tol/8/(3*8*S**3/Y)*s**2; c2_need=tol/8/(3*8*S**3/Y); chi_need=(tol/8/(3*400*S**6*B1**2/Y))**2
print("strength s = 10^%.1f; needed: e+2chi <= 10^%.1f, loss coefficient <= 10^%.1f, chi <= 10^%.1f"%(log10(s),log10(et_need),log10(c2_need),log10(chi_need)))
E=-min(log10(et_need/4),log10(chi_need)); N1=(E+log10(chi4))/4
def twist(N,d):
    th=mpf("0.0135")/d; mst=ceil(max((E+1+log10(1/d))/log10(th),(4*N+1+log10(1/d))/log10(th))); R=mst/d; eta=eta2*P10(-2*N)
    kap=min(c2_need/2,1)*d/275; kap=min(kap,1/(44*mst)); gmax=kap/4/(36*mst**4*R); gmin=264*mst**4*eta*R**2/(kap/4); one=264*mst**4*eta*R**9/(kap/2)
    return th,mst,kap,gmin,gmax,one
N=mpf(sys.argv[1]) if len(sys.argv)>1 else mpf(80)
best=min(((twist(N,mpf(k)/1000)[5],k) for k in range(1,5)))[1]; d=mpf(best)/1000; th,mst,kap,gmin,gmax,one=twist(N,d)
print("condition from chi: -log10 lambda >= %.2f"%N1); print("at lambda = 10^-%s: slot d = %s, m* = %s, kappa <= 10^%.1f, window for g: 10^%.1f <= g <= 10^%.1f"%(mp.nstr(N,6),mp.nstr(d,3),mp.nstr(mst,8),log10(kap),log10(gmin),log10(gmax)))
lam=P10(-N); dst=lam/10; sh=ct*(3*chi4*lam**4)**(mpf(1)/4)*dst**(-mpf(1)/2)*mpf(5); corner=3*36*(2*D)**mpf("1.5")
ok=[("chi",2*chi4*lam**4,et_need/2),("chi (commutator errors)",chi4*lam**4,chi_need),("hops only",one,mpf(1)),("window for g",gmin,gmax),("last shells",sh,B_shell/100),("corners",corner,B_corner),("kernel",condJ(n),mpf(1))]
for a,b,c_ in ok: print("  %-26s 10^%8.2f <= 10^%8.2f  %s"%(a,log10(b),log10(c_),"ok" if b<=c_ else "FAIL"))
print("window for g along lambda -> 0 (theorem: 10^50 (N/80)^6 lambda^2 <= g <= 10^-40 (80/N)^6):")
for NN in (80,100,200,1000,10**4,10**6):
    a_=twist(mpf(NN),d); lo=log10(a_[3])+2*NN; up=log10(a_[4]); f=6*log10(mpf(NN)/80); print("  N=%7d: g_min/lambda^2 = 10^%.1f (<= %.1f), g_max = 10^%.1f (>= %.1f), hops only 10^%.1f"%(NN,lo,50+f,up,-40-f,log10(a_[5]))); assert lo<=50+f-1 and up>=-40-f+1 and a_[5]<1
for r_ in TAB:
    U,g_,e44,e22,e24,X,al,J=r_; u=-e24+e44; V0=-e44-e22+2*e24; r1=(u*u+8*X*X)**.5; r2=((u+V0)**2+8*X*X)**.5; dm=-.5*(abs(u)/r1+(u+V0)/r2); de=(1-dm)/2; print("  U=%-4s g/(alpha-alpha_*) = %.4f, delta_e = %.4f"%(U,V0*de*de/(al*J),de))
print("RESULT lambda0_a", "OK" if all(b<=c_ for _,b,c_ in ok) else "FAIL")
sys.exit(0 if all(b<=c_ for _,b,c_ in ok) else 1)

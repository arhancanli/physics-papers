# temperature_2.py: lower bounds of c(T), equation (2.9) of the paper, written separately from temperature_1.py and by another method.
# Method: every integrand is a function of C=1-E/6 only.  int T_n(C) d^3q/(2pi)^3 is an exact fraction (closed walks on Z^3).
# So an integral of f(C) is  sum_i W_i f(C_i)  (Chebyshev nodes) with error <= 4 M rho^-(N-1)/(rho-1), M=sup|f| on the
# Bernstein ellipse rho (f analytic inside; bound by hand formulas in ball arithmetic).  int 1/E: Watson, Gamma functions.
# Weight: w=1-beta E if beta<=1/12, else the smooth majorant (t+sqrt(t^2+del^2))/2 of (1-beta E)^+, t=1-beta E.
# For eps in a cell [a,b] (4/9 is a cell end), any tangent point (e,z) with z<=e and any beta:
#   c >= 1/2 - 3 beta(1-eps) - P0 - 6 eps P1 - 6 z(eps) P2, linear in eps, z(eps)=min(eps,4/3-2eps),
#   P0=int w (g-y g')/E, P1=int w g', P2=int w g' C (must be >=0), y=2 E D, D=3(e+z C), g(y)=sqrt(y)/2 coth(sqrt(y)/2T).
import sys,time,resource,math
from flint import arb,fmpz,ctx
import numpy as np
ctx.prec=200
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>550: print("MEMORY STOP",m); sys.exit(1)
    return m
import os
N=int(os.environ.get('FS_N','1600')); DEL=arb(int(os.environ.get('FS_DEL_MILLI','20')))/1000; CELLS=tuple(int(v) for v in os.environ.get('FS_CELLS','40,10').split(',')); PI=arb.pi()
t0=time.time()
def walks(m):                       # closed walks of length 2m on Z^3
    s=fmpz(0); b=fmpz(1)            # b=C(m,k)^2
    c=fmpz(1)                       # C(2k,k)
    r=fmpz(1)
    for k in range(m+1):
        s+=r*r*c
        r=r*(m-k)//(k+1); c=c*(2*(2*k+1))//(k+1)
    return s*fmpz(math.comb(2*m,m))
J=N//2
a=[walks(m) for m in range(J)]
assert [int(x) for x in a[:4]]==[1,6,90,1860]
p36=[fmpz(1)]
for _ in range(J): p36.append(p36[-1]*36)
# T_{2j}(C)=U_j(X), X=C^2, U_{j+1}=2(2X-1)U_j-U_{j-1}
mom=[arb(1)]; U0=[fmpz(1)]; U1=[fmpz(-1),fmpz(2)]
for j in range(1,J):
    s=fmpz(0)
    for k,co in enumerate(U1): s+=co*a[k]*p36[j-k]
    mom.append(arb(s)/arb(p36[j]))
    n=[fmpz(0)]*(j+2)
    for k,co in enumerate(U1): n[k+1]+=4*co; n[k]-=2*co
    for k,co in enumerate(U0): n[k]-=co
    U0,U1=U1,n
cosT=[(PI*k/(2*N)).cos() for k in range(4*N)]
C=[cosT[2*i+1] for i in range(N)]          # nodes cos((2i+1)pi/2N)
W=[]
for i in range(N):
    s=arb(0)
    for j in range(1,J): s+=mom[j]*cosT[(2*j*(2*i+1))%(4*N)]
    W.append((1+2*s)/N)
Wf=np.array([float(x) for x in W]); Cf=np.array([float(x) for x in C]); Ef=6*(1-Cf)
W3=arb(6).sqrt()/(32*PI**3)*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()/6
# control of the closed form: int 1/E = (1/6) int sum C^2k: partial sum below, tail ~ k^-3/2
ps=sum(float(arb(a[k])/arb(p36[k])) for k in range(J))/6
print("RESULT setup N=%d, %.1fs, %.0f MB; int1=%s; int C^2=%s (1/6); int 1/E Watson=%s; walk sum %.6f + tail %.6f"%(N,time.time()-t0,guard(),sum(W,arb(0)).str(8),sum((w*c*c for w,c in zip(W,C)),arb(0)).str(8),W3.str(12),ps,2*(3/(4*math.pi))**1.5*2/math.sqrt(J-.5)/6))
def zz(e): return min(e,4/3-2*e)
def floatP(T,e,z,be):
    E=Ef;D=3*(e+z*Cf);y=2*E*D;x=np.sqrt(np.maximum(y,1e-300))/(2*T);co=1/np.tanh(x)
    g=T*x*co;g1=(co-x/np.sinh(np.minimum(x,300))**2)/(8*T*x)
    t=1-be*E;d=float(DEL)
    w=t if be<=1/12 else (t+np.sqrt(t*t+d*d))/2
    w0=1. if be<=1/12 else (1+math.sqrt(1+d*d))/2
    P0=T*w0*float(W3)+np.dot(Wf,(w*(g-y*g1)-T*w0)/E)
    return P0,np.dot(Wf,w*g1),np.dot(Wf,w*g1*Cf)
def G(T,e,be,z=None):
    z=zz(e) if z is None else z
    P0,P1,P2=floatP(T,e,z,be); return .5-3*be*(1-e)-P0-6*e*P1-6*z*P2
def best(T,e,z=None):                          # float choice of beta
    cand=[(G(T,e,b,z),b) for b in (0.,1/12)]
    for lo,hi in ((0.,1/12),(1/12+1e-9,.25)):
        phi=(math.sqrt(5)-1)/2;l,h=lo,hi
        x1=h-phi*(h-l);x2=l+phi*(h-l);f1=G(T,e,x1,z);f2=G(T,e,x2,z)
        for _ in range(30):
            if f1>f2: h,x2,f2=x2,x1,f1;x1=h-phi*(h-l);f1=G(T,e,x1,z)
            else: l,x1,f1=x1,x2,f2;x2=l+phi*(h-l);f2=G(T,e,x2,z)
        cand.append((max(f1,f2),(l+h)/2))
    return max(cand)
def quaderr(T,e,z,be,soft):                    # rigorous error of the three quadratures
    bst=None
    for r in [1+k/1000 for k in range(5,50)]+[1.05,1.07,1.1,1.15,1.2,1.3,1.4]:
        r=arb(r); A=(r+1/r)/2; B=(r-1/r)/2; da=6*(A-1); Em=6*(1+A)
        if soft:
            C0=1-1/(6*be)
            if not (6*be*B*(1-(C0/A)**2).sqrt()<DEL): continue
        S=Em*3*(e+z*A)/(2*T*T); nn=int(float(S)**.5)+3
        assert PI**2*nn**2>2*S
        H=arb(1);H1=arb(0);ok=True
        for n in range(1,nn+1):
            q=3*(e+z)/z; R=(q*q+4*T*T*PI**2*n*n/z).sqrt(); f1=R-q-da; f2=q+R-Em
            if not (f1>0 and f2>0): ok=False;break
            Ln=z/(4*T*T)*f1*f2
            H+=2*S/Ln; H1+=2*PI**2*n*n/Ln**2
        if not ok: continue
        H+=4*S/(PI**2*nn); H1+=8/(PI**2*nn)
        wm=1+be*Em+(DEL if soft else 0)
        fac=4/(r**(N-1)*(r-1))
        er=((wm*T*(H+S*H1)+2*T)/da*fac, wm*H1/(4*T)*fac, A*wm*H1/(4*T)*fac)
        if bst is None or er[0]<bst[0]: bst=er
    assert bst is not None and bst[0]<arb(1)/10**6, ("quadrature",float(T),float(e),float(be))
    return [x.upper() for x in bst]
def certP(T,e,z,be):
    soft=not (be<=arb(1)/12)
    w0=(1+(1+DEL*DEL).sqrt())/2 if soft else arb(1)
    s0=s1=s2=arb(0)
    for i in range(N):
        c=C[i];E=6*(1-c);y=2*E*3*(e+z*c);x=y.sqrt()/(2*T);sh=x.sinh();co=x.cosh()/sh
        g=T*x*co;g1=(co-x/(sh*sh))/(8*T*x);t=1-be*E
        w=(t+(t*t+DEL*DEL).sqrt())/2 if soft else t
        s0+=W[i]*(w*(g-y*g1)-T*w0)/E; v=W[i]*w*g1; s1+=v; s2+=v*c
    er=quaderr(T,e,z,be,soft); u=arb(0,1)
    return T*w0*W3+s0+u*er[0], s1+u*er[1], s2+u*er[2], er
def eta(x):
    x=arb(x); r=arb(0)
    for p in ((1+x)/2,(1-x)/2): r-=p*p.log()
    return r
def epsminus(T):                               # certified lower bound, equation (2.7)
    Tf=float(T); M=.999999
    for _ in range(500): M=math.tanh(3*M/Tf)
    M=min(M,1-1e-12); rhs=arb(3)/2*arb(M)**2+T*eta(M)
    lo,hi=0.,M
    for _ in range(60):
        m=(lo+hi)/2
        if m>0 and (3*arb(m)+T*eta(m)<rhs): lo=m
        else: hi=m
    assert 3*arb(lo)+T*eta(lo)<rhs             # left side increases up to tanh(3/T) >= M
    return lo
def certify(Ts,elo=None,ncell=(40,10),ehi=None,verbose=True):
    T=arb(Ts); Tf=float(T); es=epsminus(T) if elo is None else elo
    top=float((arb(12).sqrt()/6).upper())+1e-12 if ehi is None else ehi
    f49=arb(4)/9; cells=[]
    if es<4/9:
        pts=[arb(es+(4/9-es)*k/ncell[0]) for k in range(ncell[0])]+[f49]; cells+=list(zip(pts,pts[1:]))
        q0=f49
    else: q0=arb(es)
    pts=[q0]+[arb(float(q0)+(top-float(q0))*k/ncell[1]) for k in range(1,ncell[1]+1)]; cells+=list(zip(pts,pts[1:]))
    worst=None;minP2=None;maxer=0.;fl=9.
    for a1,b1 in cells:
        m=(float(a1)+float(b1))/2; v,be=best(Tf,m); fl=min(fl,v,best(Tf,float(a1))[0],best(Tf,float(b1))[0])
        e=arb(m); z=arb(zz(m)); B=arb(be)
        P0,P1,P2,er=certP(T,e,z,B)
        assert P2>0 or (P2+arb(1)/10**6>0 and be<1e-6), ("sign",m,be,P2)
        p2=float(P2.lower()); minP2=p2 if minP2 is None else min(minP2,p2); maxer=max(maxer,float(er[0]))
        for x in (a1,b1):
            zx=x if m<4/9 else arb(4)/3-2*x
            val=arb(1)/2-3*B*(1-x)-P0-6*x*P1-6*zx*P2
            lo=float(val.lower())
            if worst is None or lo<worst[0]: worst=(lo,m,be)
    if verbose: print("RESULT T=%-5s eps_->=%.5f  c_S>=%.5f (worst cell eps=%.4f beta=%.4f) float optimum %.5f  min P2=%.2e  max quad err %.1e  %.0fs %.0fMB"%(Ts,es,math.floor(worst[0]*1e5)/1e5,worst[1],worst[2],fl,minP2,maxer,time.time()-t0,guard())); sys.stdout.flush()
    return worst
if __name__=="__main__":
    for Ts in sys.argv[1:]: certify(Ts,ncell=CELLS)
    print("RESULT temperature_2 done")

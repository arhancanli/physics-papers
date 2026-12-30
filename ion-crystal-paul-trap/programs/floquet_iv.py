#!/usr/bin/env python3
# PROGRAM A, part 1 (rigorous, python-flint arb, 200 bits): crystal orbit and Floquet data for a BOX of trap parameters.
# usage: floquet_iv.py OUT M az w_az a1 w_a1 a2 w_a2 q w_q qzmax   : a_z in az(1+-w_az), a_x in a1+-w_a1, a_y in a2+-w_a2, q_x in q(1+-w_q), -q_y in q(1+-w_q), |q_z|<=qzmax, gamma=a_z (length unit)
# Balls are balls in the Wiener algebra: mid = finite cosine/exponential sum, err = l1 norm of the rest. The laws a_x+a_y+a_z=0 and q_x+q_y+q_z=0 are NOT used (superset).
import sys, os
from flint import arb, ctx
if os.path.exists(os.environ.get("STOPFILE") or "/nonexistent/stop"): sys.exit("REFUSED: stop file")
ctx.prec=200
def iv(m,r): return arb(m)+arb(0,arb(r).upper())
def up(x): return arb(x).upper()           # upper bound as exact arb
def mx(*a):
    r=a[0]
    for b in a[1:]: r=b if b>r else r
    return r
def fl_up(x):
    f=float(arb(x).upper()); return f*(1+1e-14)+1e-300
# table of cos(2mt), sin(2mt) at t=(2j+1)h/2, h=(pi/2)/K: |f| at the midpoints plus (h/2) sum |2m f_m| bounds sup|f| (f has real coefficients, so |f(-t)|=|f(t)| and period pi)
KT=512; TAB=None
def supnorm(c): # c: dict m -> arb (small balls allowed); upper bound of max_t |sum c_m e^{2imt}|
    global TAB
    if TAB is None: TAB=[[(( arb.pi()*(2*j+1)*m/(2*KT)).cos(),(arb.pi()*(2*j+1)*m/(2*KT)).sin()) for m in range(0,9)] for j in range(KT)]
    lip=sum((abs(2*m*v) for m,v in c.items()),arb(0))*arb.pi()/(4*KT); best=arb(0)
    for row in TAB:
        x=c.get(0,arb(0)); y=arb(0)
        for m,v in c.items():
            if m: x=x+v*row[abs(m)][0]; y=y+(v if m>0 else -v)*row[abs(m)][1]
        r=x*x+y*y
        if r.upper()>best: best=arb(r.upper())
    return up(best.sqrt()+lip)
def orbit(a,qz):
    # z0=1+delta, |delta|_W<=rho: delta''+3a delta = a[(1+delta)^-2-1+2 delta] - 2 qz cos2t (1+delta)
    amax,amin=arb(a.upper()),arb(a.lower())
    if qz==0: return arb(0),arb(0),arb(0)
    rt=arb(qz)*arb("0.6"); r0=rt/100
    for _ in range(60):
        rho=rt+r0; n=(1-rho)**-2-1-2*rho
        nt=up((amax*n+2*qz*(1+rho))/(4-3*amax)); n0=up((amax*n+qz*rt)/(3*amin))
        if nt<=rt and n0<=r0: break
        rt=rt if nt<=rt else up(nt*arb("1.001")); r0=r0 if n0<=r0 else up(n0*arb("1.01"))
    else: sys.exit("orbit: no ball")
    rho=up(rt+r0); lip=(2*amax*((1-rho)**-3-1)+2*qz)/(3*amin)
    assert lip<1 and rho<arb("0.1"); return rho,rt,r0
def floquet(A,q,eps,eps0,M):
    # X''+(A+2q cos2t+e(t))X=0, |e|_W<=eps, |mean of e|<=eps0. X=e^{i b t} sum c_m e^{2imt}, c_0=1. returns b (ball), mid list, err (l1), all normalised, and |P|_W
    qa=abs(q).upper(); b=(A+q*q/2).sqrt()
    def gap(b): # min over m!=0 of (b+2m)^2-A
        g1=(2-b)**2-A; assert g1>0 and b<1 and b>0; return arb(g1.lower())
    def solve(b):
        g=gap(b); kap=(2*qa+eps)/g; assert kap<1
        bm,Am,qm=arb(b.mid()),arb(A.mid()),arb(q.mid()); c={m:arb(0) for m in range(-M-1,M+2)}; c[0]=arb(1)
        for _ in range(3*M+10):
            c={m:(arb(1) if m==0 else (arb(((qm*(c[m-1]+c[m+1]))/((bm+2*m)**2-Am)).mid()) if abs(m)<=M else arb(0))) for m in range(-M-1,M+2)}
        # defect of the approximate solution for ALL parameters in the box (modes +-(M+1) included), plus e*c
        nc=sum((abs(v) for v in c.values()),arb(0)); d=arb(0)
        for m in range(-M-1,M+2):
            if m==0: continue
            r=q*((c[m-1] if abs(m-1)<=M else 0)+(c[m+1] if abs(m+1)<=M else 0))/((b+2*m)**2-A)-c[m]; d+=abs(r)
        # best split: parametric part of the defect in l1, then contraction
        err=up((d+eps*nc/g)/(1-kap)); return c,err,up(nc)
    best=None   # b contains G(b) (a continuous map): a solution beta lies in b, hence in G(b)
    for _ in range(80):
        c,err,nc=solve(b); F=(A+q*(c[1]+c[-1])+arb(0,(qa*err+eps0+eps*(nc-1+err)).upper())).sqrt()
        if b.contains(F):
            best=F
            if F.rad()>b.rad()*arb("0.98"): break
            b=F
        elif best is not None: break
        else: b=arb(F.mid())+arb(0,(arb(F.rad())*arb("1.05")+abs(arb(F.mid())-arb(b.mid()))).upper())
    assert best is not None; b=best; c,err,nc=solve(b)
    # weighted error: delta_m((b+2m)^2-A) = q(...)+...: sum |b+2m||delta_m| <= max_m |b+2m|/((b+2m)^2-A) * [ (2q+eps) err + weighted defect ]
    wd=arb(0)
    for m in range(-M-1,M+2):
        if m==0: continue
        r=q*((c[m-1] if abs(m-1)<=M else 0)+(c[m+1] if abs(m+1)<=M else 0))/((b+2*m)**2-A)-c[m]; wd+=abs(r)*abs(b+2*m)
    k1=(2-b)/((2-b)**2-A)   # largest at m=-1 (x/(x^2-A) decreasing)
    werr=up(wd+k1*((2*qa+eps)*err+eps*nc))
    cm=max(float(abs(v).upper()) for v in c.values())
    SS=sum(((b+2*m)*c[m]*c[m] for m in range(-M,M+1)),arb(0))+arb(0,(2*werr*(arb(cm)+err)+werr*err).upper())
    assert SS>0; s=(2*SS).sqrt()**-1; sm=arb(s.mid())
    mid=[c[m]*sm for m in range(-M,M+1)]; e=up(s*err+arb(s.rad())*nc)
    # one radius per mode (for the twist only): r_m <= |defect_m| + (|q|(r_{m-1}+r_{m+1}) + eps |c|)/((b+2m)^2-A), r_0=0, start r_m=err, three rounds; rest of all modes |m|>M in one number
    r={m:(arb(0) if m==0 else err) for m in range(-M-2,M+3)}; df={}; gm={}
    for m in range(-M-1,M+2):
        gm[m]=(b+2*m)**2-A
        if m: df[m]=abs(q*((c[m-1] if abs(m-1)<=M else 0)+(c[m+1] if abs(m+1)<=M else 0))/gm[m]-c[m])
    for _ in range(3): r={m:(up(df[m]+(qa*(r[m-1]+r[m+1])+eps*(nc+err))/gm[m]) if m in df else r[m]) for m in r}
    gt=(2*(M+1)-1)**2-A; tail=up((qa*(abs(c[M])+abs(c[-M])+r[M]+r[-M])+eps*(nc+err))/(gt-2*qa))
    ball=[c[m]+arb(0,arb(r[m]).upper()) for m in range(-M,M+1)]
    # secular energy of a displacement at rest: beta|Q|^2 u^2, of a velocity: beta|P|^2 p^2, Q=P'+i beta P (suprema over the rf phase)
    B={m:v for m,v in zip(range(-M,M+1),ball)}; wt=up((qa*(abs(c[M])+abs(c[-M])+r[M]+r[-M]+2*tail)+eps*(nc+err))/(2*M))   # wt >= sum_{|m|>M} |b+2m||c_m|, as |x|/(x^2-A) <= 1/(2M) for |x| >= 2M+1
    S1=sum(((b+2*m)*v*v for m,v in B.items()),arb(0))+arb(0,(wt*tail).upper()); assert S1>0
    cv=up(b/(2*S1)*(supnorm(B)+tail)**2); cu=up(b/(2*S1)*(supnorm({m:v*(b+2*m) for m,v in B.items()})+wt)**2)
    return b,mid,e,up(s*(nc+err)),(ball,1/(2*SS),cu,cv),up(tail)   # ball: c_0=1, not normalised; 1/(2S)=s^2 separately
def data(M,az,waz,a1,w1,a2,w2,q,wq,qz):
    a=arb(az)*iv(1,waz); ax,ay=iv(a1,w1),iv(a2,w2); q1=arb(q)*iv(1,wq); q2=arb(q)*iv(1,wq); qz=arb(qz)
    rho,rt,r0=orbit(a,qz); am=arb(a.upper()); e3=up(am*((1-rho)**-3-1)); m3=up(am*(3*r0+(1-rho)**-3-1-3*rho))
    return a,rho,[floquet(ax-a,q1,e3,m3,M),floquet(ay-a,-q2,e3,m3,M),floquet(3*a,arb(0),up(2*e3+2*qz),up(2*m3),M)]
def starts(R): return max(fl_up(r[4][2]) for r in R),max(fl_up(r[4][3]) for r in R)   # cu, cv: H2 <= (sqrt(cu)|u|+sqrt(cv)|u'|)^2
def write(out,M,a,rho,R):
    acent=float(a.mid())
    with open(out,"w") as f:
        print(M,repr(acent),fl_up(rho),fl_up(a),file=f)
        for b,mid,e,nP,ball,tl in R:
            bm=float(b.mid()); mm=[float(x.mid()) for x in mid]; ee=up(e+sum((abs(x-arb(y)) for x,y in zip(mid,mm)),arb(0)))
            print(repr(bm),fl_up(abs(b-arb(bm))),fl_up(ee),fl_up(nP),*[repr(x) for x in mm],file=f)
        for n in range(3,41): print(n,repr(acent),fl_up(up(abs(a-arb(acent)))*(1-rho)**-(n+1)+arb(acent)*((1-rho)**-(n+1)-1)),file=f)
def twist(M,a,rho,R):
    # Birkhoff form of order 4 by second-order perturbation theory, every function of t = (coefficients c_m, |m|<=L; l1 error e). Returns T' (entries as balls), a bound of det T', smallest divisor used.
    # Coordinates eta'=s eta (P with c_0=1): brackets get the factor s_j^2=1/(2S_j)=sg[j]; the true matrix is T_ij=s_i^2 s_j^2 T'_ij, so det T = (s_1 s_2 s_3)^4 det T' has the same sign
    L=2*M; z0=lambda c: (c,arb(0))
    P=[({m:v for m,v in zip(range(-M,M+1),ball[0])},tl) for b,mid,e,nP,ball,tl in R]; sg=[r[4][1] for r in R]
    n1=lambda c: sum((abs(v) for v in c.values()),arb(0))
    def mul(A,B):
        c={}; o=arb(0)
        for i,x in A[0].items():
            for j,y in B[0].items():
                if abs(i+j)<=L: c[i+j]=c.get(i+j,arb(0))+x*y
                else: o+=abs(x*y)
        return c,up(o+n1(A[0])*B[1]+A[1]*n1(B[0])+A[1]*B[1])
    def padd(F,k,A,s):
        c,e=F.get(k,({},arb(0))); c=dict(c)
        for i,x in A[0].items(): c[i]=c.get(i,arb(0))+s*x
        F[k]=(c,up(e+abs(s)*A[1]))
    def pmul(F,G):
        H={}
        for k,A in F.items():
            for l,B in G.items(): padd(H,tuple(i+j for i,j in zip(k,l)),mul(A,B),arb(1))
        return H
    def lin(j):
        u=[0]*6; v=[0]*6; u[2*j]=1; v[2*j+1]=1; return {tuple(u):P[j],tuple(v):({-m:x for m,x in P[j][0].items()},P[j][1])}
    X,Y,Z=lin(0),lin(1),lin(2); x2,y2,z2=pmul(X,X),pmul(Y,Y),pmul(Z,Z)
    def comb(*T):
        F={}
        for s,G in T:
            for k,A in G.items(): padd(F,k,A,arb(s))
        return F
    r2=comb((1,x2),(1,y2)); V3=comb((-1,pmul(z2,Z)),(arb(3)/2,pmul(Z,r2))); V4=comb((1,pmul(z2,z2)),(-3,pmul(z2,r2)),(arb(3)/8,pmul(r2,r2)))
    h=lambda n: ({0:arb(a.mid())},up(arb(a.rad())*(1-rho)**-(n+1)+arb(a.mid())*((1-rho)**-(n+1)-1)))
    V3={k:mul(A,h(3)) for k,A in V3.items()}; V4={k:mul(A,h(4)) for k,A in V4.items()}
    Q=[[arb(0)]*3 for _ in range(3)]
    def put(ex,v):
        l=[j for j in range(3) for _ in range(ex[j])]; Q[l[0]][l[1]]+=v/2; Q[l[1]][l[0]]+=v/2
    for k,(c,e) in V4.items():
        if k[0]==k[1] and k[2]==k[3] and k[4]==k[5]: put((k[0],k[2],k[4]),c.get(0,arb(0))+arb(0,e.upper()))
    G={}; mind=arb(9)
    for k,A in V3.items(): G.setdefault((k[0]-k[1],k[2]-k[3],k[4]-k[5]),{})[tuple(min(k[2*j],k[2*j+1]) for j in range(3))]=A
    for kk,D in G.items():
        div={m:sum((kk[j]*R[j][0] for j in range(3)),arb(2*m)) for m in range(-L,L+1)}; md=arb(abs(div[0]).lower())
        for v in div.values():
            assert not v.contains(0); md=arb(abs(v).lower()) if abs(v).lower()<md else md
        mind=md if md<mind else mind    # modes beyond L have larger divisors: 2(L+1)-|k.b| > 1
        for c1,(f1,e1) in D.items():
            for c2,(f2,e2) in D.items():
                w=sum((f1[m]*f2[m]/div[m] for m in f1 if m in f2),arb(0))+arb(0,((e1*n1(f2)+e2*n1(f1)+e1*e2)/md).upper()); ex=[abs(kk[j])+c1[j]+c2[j] for j in range(3)]
                for j in range(3):
                    if kk[j] and ex[j]:
                        x=ex[:]; x[j]-=1; put(x,-w*kk[j]*ex[j]/2*sg[j])
    T=[[2*Q[i][j] for j in range(3)] for i in range(3)]
    # upper bound of det T from signs: if T11,T22,T33>0: det = -T11(T23^2-T33 T22) - T22 T13^2 + 2 T12 T13 T23 - T33 T12^2 <= -lo(T11) lo(T23^2-T33 T22) - lo(T22) lo(T13^2) + 2|T12||T13||T23|
    lo=lambda x: arb(x.lower()); hi=lambda x: arb(abs(x).upper()); g=lo(T[1][2]*T[1][2]-T[2][2]*T[1][1]); up_det=arb(1)
    if lo(T[0][0])>0 and lo(T[1][1])>0 and lo(T[2][2])>0 and g>0 and not T[0][2].contains(0): up_det=arb((-lo(T[0][0])*g-lo(T[1][1])*lo(T[0][2]*T[0][2])+2*hi(T[0][1])*hi(T[0][2])*hi(T[1][2])).upper())
    return T,up_det,mind
if __name__=="__main__":
    out,M=sys.argv[1],int(sys.argv[2]); a,rho,R=data(M,*sys.argv[3:12]); write(out,M,a,rho,R)
    for b,mid,e,nP,ball,tl in R: print("beta",b.str(8),"P err %.3g |P| %.6g"%(fl_up(e),fl_up(nP)))
    if len(sys.argv)>12:
        T,det,md=twist(M,a,rho,R)
        for r in T: print("T",*["%.5f+-%.2g"%(float(x.mid()),float(x.rad())) for x in r])
        print("det T <= %.4g"%fl_up(det),"min divisor %.4f"%float(arb(md).lower()),"twist OK" if det<0 else "twist UNDECIDED")
    print("rho %.4g RESULT floquet box OK"%fl_up(rho))

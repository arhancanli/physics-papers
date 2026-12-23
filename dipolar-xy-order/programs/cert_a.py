# Program A.  Proves the finite inequality of the paper (Proposition "Certificate") for hopping r^-3 on the square and the triangular lattice and for
# nearest neighbours on fcc and bcc.  usage: python cert_a.py [sq] [tri] [fcc] [bcc]
# Rounding.  Constants and tables of phi, cos, sin come from mpmath interval arithmetic (iv).  The large arrays are doubles.  They are used only in
# expressions built from nonnegative numbers by +, *, /, sqrt; each operation has relative error at most 2^-53, so one factor UP=1+1e-13 or DN=1-1e-13
# at the end encloses up to 800 operations, and the factor UPS=1+1e-9 a sum of up to 4 million terms in any order.  Differences are taken last.
import sys,time,math
import numpy as np
from mpmath import iv,mpf
iv.prec=320
UP,DN,UPS=1+1e-13,1-1e-13,1+1e-9
PI=iv.pi
def hi(x): return float(np.nextafter(float(mpf(x.b)),np.inf))         # double above / below an interval
def lo(x): return float(np.nextafter(float(mpf(x.a)),-np.inf))
q_=lambda a,b=1: iv.mpf(a)/b
def erfc(x):                                                          # 1-2/sqrt(pi) x e^{-x^2} sum (2x^2)^n/(2n+1)!!, positive series, geometric tail
    y=2*x*x; t=iv.mpf(1); S=iv.mpf(1); n=0; Y=float(mpf(y.b))
    while True:
        n+=1; t=t*y/(2*n+1); S+=t
        if 2*n+3>2*Y and float(mpf(t.b))<1e-80: break
    return 1-2/iv.sqrt(PI)*x*iv.exp(-x*x)*(S+iv.mpf([0,1])*t)
phi=lambda w: 2*iv.exp(-PI*w*w)-2*PI*w*erfc(iv.sqrt(PI)*w)            # int_1^oo s^(-3/2) exp(-pi s w^2) ds, decreasing and convex in w>=0
gfun=lambda q: iv.exp(-PI*q)/(PI*q)+iv.sqrt(PI)*erfc(iv.sqrt(PI*q))/(2*(PI*q)**1*iv.sqrt(PI*q))   # int_1^oo s^(1/2) exp(-pi s q) ds
ent=lambda r: -(r*iv.log(r)+(1-r)*iv.log(1-r))                        # entropy of one site
def law(th,P): return lambda r: iv.mpf(th)*iv.exp(iv.log(2*r)/P)/(1-iv.log(2*r)/10)       # T(r)=theta f^(1/P)/(1+0.1 ln(1/f)), f=2r

class Phi:                                                            # table of phi: chord = upper bound (convexity), chord minus h^2/8 max phi'' = lower bound
    n=1024; top=4.25
    def __init__(s):
        w=[q_(j,s.n) for j in range(int(s.top*s.n)+2)]; v=[phi(x) for x in w]
        s.u=np.array([hi(x) for x in v]); s.l=np.maximum([lo(x) for x in v],0.); s.gap=np.array([hi(4*PI*iv.exp(-PI*x*x)/(8*s.n**2)) for x in w])
    def _ix(s,w): x=np.minimum(w,s.top)*s.n; j=x.astype(np.int64); return j,x-j       # exact: n is a power of 2
    def up(s,w): j,t=s._ix(w); return ((1-t)*s.u[j]+t*s.u[j+1])*UP
    def dn(s,w): j,t=s._ix(w); return np.where(w<s.top,np.maximum(((1-t)*s.l[j]+t*s.l[j+1])*DN-s.gap[j]*UP,0.),0.)

class Plane:                                                          # hopping r^-3 on a plane lattice; unit cell of area 1; k=2 pi u, u in [-1/2,1/2]^2, half zone
    P=2; r0=q_(5,10000); boot=True
    def __init__(s,sg,N=256,lev=8,nodes=110):
        F=Phi(); s.F=F; c=iv.mpf(1) if sg==0 else 2/iv.sqrt(iv.mpf(3)); clo,chi=lo(c),hi(c)
        q1=lambda a,b:a*a+sg*a*b+b*b; q2=lambda a,b:a*a-sg*a*b+b*b      # |x|^2=c q1, |m+u|^2=c q2; both exact in double for the points used
        R=range(-6,7); X=[(a,b) for a in R for b in R if (a>0 or (a==0 and b>0)) and q1(a,b)<=11]; g=[gfun(c*q1(a,b)) for a,b in X]    # one of x,-x
        M=[(a,b) for a in R for b in R if q2(a,b)*chi<20]; fm=[phi(iv.sqrt(c*q2(a,b))) for a,b in M]
        tail=1e-8                                                     # much more than sum_{|m|^2>=20} phi(|m|-1) < 1e-13 (|u|+radius<1, phi(w)<=2 exp(-pi w^2)) and than the terms g with q1>11
        s.z=2*PI*(-q_(2,3)+2*sum(g)+sum(fm)+iv.mpf([0,1])*q_(1,10**8)); s.zlat=s.z*iv.sqrt(c)**3    # nearest distance 1: area 1/c, z_lat=area^(-3/2) z
        zl,zu=lo(s.z),hi(s.z); tp=(lo(2*PI),hi(2*PI))
        # cells: shells of squares; centre 2^-l n/(2N) with odd integers n, half side 2^-l/(2N) = one unit of n
        A=[];B=[];H=[];C=[];Cx=[]
        odd=np.arange(1,N,2); full=np.arange(1-N,N,2)
        for l in range(lev):
            n1,n2=np.meshgrid(odd,full,indexing='ij'); m=np.maximum(n1,abs(n2))>N//2; n1,n2=n1[m],n2[m]; e=2.**-l/(2*N)
            per=2*N*2**l; T=np.array([hi(iv.cos(2*PI*j/per)) for j in range(min(12*N,per)+1)]); D=np.zeros(len(n1)); Dx=np.zeros(len(n1)); hp=per//2
            for (a,b),gg in zip(X,g):                                 # largest cos(k.x) on the cell: at an integer end point, or 1
                J=a*n1+b*n2; w=abs(a)+abs(b); t1=abs(J-w)%per; t2=abs(J+w)%per; t1=np.minimum(t1,per-t1); t2=np.minimum(t2,per-t2)
                one=(np.floor_divide(J+w,per)*per>=J-w); D+=2*lo(gg)*np.maximum(1-np.where(one,1.,np.maximum(T[t1],T[t2]))-1e-15,0)
                low=(np.floor_divide(J+w-hp,per)*per+hp>=J-w); Dx+=2*hi(gg)*(1-np.where(low,-1.,np.minimum(T[t1],T[t2]))+1e-15)
            A.append(n1*e);B.append(n2*e);H.append(np.full(len(n1),e));C.append(D*DN);Cx.append(Dx*UP)
        u1,u2,s.e,D,Dx=[np.concatenate(x) for x in (A,B,H,C,Cx)]; s.w=2*(2*s.e)**2; rad=s.e*math.sqrt(chi*(2+sg))*UP
        dist=[np.maximum(np.sqrt(clo*q2(a+u1,b+u2))*DN-rad,0.) for a,b in M]; near=[d for d in dist if d.min()<2.2]; far=sum(F.up(d) for d in dist if d.min()>=2.2)*UP
        fn=[F.up(d) for d in near]; e=(D+sum(max(lo(x),0) for x in fm))*DN-(sum(fn)+far)*UP-tail
        s.om=e*tp[0]/zu*DN; assert s.om.min()>0; s.ommax=float((Dx+sum(hi(x) for x in fm)*UP-sum(F.dn(d+2*rad*UP) for d in dist)*DN+tail).max())*tp[1]/zl*UP; s.v=np.sqrt(chi*q2(u1,u2))*UP+rad; s.v*=UP; s.u=(u1,u2)
        # central square |u_i|<=R0, inside the disc |u|<=u0: omega>=k0 |u|
        R0=q_(1,2**(lev+1)); u0=iv.sqrt(c*(2+sg))*R0; mm=[iv.sqrt(c*q2(a,b)) for a,b in M if (a,b)!=(0,0)]
        s.k0=lo(2*PI*((2-phi(u0))/u0-2*PI*u0*(sum(iv.exp(-PI*(x-u0)**2) for x in mm)+q_(1,10**8)))/s.z); s.u0=u0; assert s.k0>0
        s.I1,s.I2=hi(2*PI*u0/iv.mpf(s.k0)),hi(4*PI/3*u0*iv.sqrt(u0)/iv.sqrt(iv.mpf(s.k0)))        # int 1/omega and int omega^-1/2 over the disc
        # majorant Lambda(rho,cell)/z of lam_q(k)/z for |q|/2pi<=rho
        s.rho=np.geomspace(.004,s.v.max()*UP,nodes); s.rho[-1]=s.v.max()*UP; G2=hi(PI*PI*2*sum(a*c*q1(*x) for a,x in zip(g,X))); G0=hi(4*sum(g))
        s.LA=np.empty((nodes,len(u1))); s.LA0=np.empty(nodes); d0=np.array([max(lo(x-u0),0.) for x in mm])
        for i,ro in enumerate(s.rho):
            dg=min(G2*ro*ro*UP,G0)+tail; t=far+dg
            for d,f in zip(near,fn): t=t+np.maximum(f-F.dn(np.sqrt(d*d+ro*ro)*UP),0)
            s.LA[i]=t*(tp[1]/zl)*UP; s.LA0[i]=(max(2-F.dn(np.array([ro*UP]))[0],0)+dg+np.sum(F.up(d0)-F.dn(np.sqrt(d0*d0+ro*ro)*UP)))*tp[1]/zl*UPS
        s.ix=np.minimum(np.searchsorted(s.rho,s.v),nodes-1); s.zT=s.zlat; s.pair=False
    def counting(s,eta0):                                             # N(omega)<=n omega^2 for omega<=eta0
        m=s.om<=eta0; k=min(s.k0,float((s.om[m]/s.v[m]).min())*DN) if m.any() else s.k0; return PI/iv.mpf(k)**2
    def lin(s,E,r): return 4*r*E                                      # bound of 4 sum t|cos|G^2/z

class Space:                                                          # nearest neighbours, one class of bonds, d=3; p=pi 2^-l n/N with odd n
    P=q_(3,2); r0=q_(2,1000); boot=False
    V={'bcc':[(1,0,0),(0,1,0),(0,0,1),(1,1,1)],'fcc':[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(0,1,-1),(1,0,-1)]}
    def __init__(s,nm,N=48,lev=6):
        V=np.array(s.V[nm]); s.nv=len(V); s.z=s.zT=iv.mpf(2*len(V)); odd=np.arange(1,N,2); full=np.arange(1-N,N,2); O1=[];O2=[];CA=[];W=[]
        for l in range(lev):
            n=np.meshgrid(odd,full,full,indexing='ij'); m=np.max([abs(x) for x in n],0)>N//2; n=np.array([x[m] for x in n]); per=2*N*2**l; h=hi(PI/(N*2**l))
            c_=[iv.cos(2*PI*j/per) for j in range(min(3*N+4,per)+1)]; cu=np.array([hi(x) for x in c_]); ca=np.array([hi(abs(x)) for x in c_]); sn=np.array([float(mpf(iv.sin(2*PI*j/per).mid)) for j in range(len(c_))])
            oc=np.zeros(n.shape[1]); gr=np.zeros(n.shape); mc=np.zeros(n.shape[1]); rem=0.
            for v in V:
                J=v@n; w=int(abs(v).sum()); t=abs(J)%per; sg=np.sign(J)*np.where(t>per//2,-1,1); t=np.minimum(t,per-t); oc+=np.maximum(1-cu[t]-1e-15,0); gr+=np.outer(v,sg*sn[t])
                a,b=J-w,J+w; hp=per//2; one=np.floor_divide(b,hp)*hp>=a; f=lambda x:ca[np.minimum(abs(x)%per,per-abs(x)%per)]; mc+=np.where(one,1.,np.maximum(f(a),f(b))); rem+=(w*h)**2/2
            sl=(np.abs(gr).sum(0)+1e-13)*h/s.nv*UP; u=(oc*DN-rem*UP)/s.nv-1e-15; O1.append((u-sl)-1e-15);O2.append((u+sl)-1e-15);CA.append(mc/s.nv*UP);W.append(np.full(n.shape[1],2/(N*2.**l)**3*UP))
        s.om=np.stack([np.concatenate(O1),np.concatenate(O2)]); s.ca=np.concatenate(CA); s.w=np.concatenate(W); assert s.om.min()>0
        # central cube: 1-cos t>=t^2/2(1-t^2/12); smallest eigenvalue of V^T V is 1 (checked: V^T V-1 is positive semidefinite, by its principal minors)
        A=V.T@V-np.eye(3,dtype=int); det=lambda a:a[0][0] if len(a)==1 else (a[0][0]*a[1][1]-a[0][1]*a[1][0]) if len(a)==2 else sum((-1)**j*a[0][j]*det([[a[i][k] for k in range(3) if k!=j] for i in (1,2)]) for j in range(3))
        assert all(det([[int(A[i][j]) for j in I] for i in I])>=0 for I in ([0],[1],[2],[0,1],[0,2],[1,2],[0,1,2]))
        R0=PI/2**lev; t0=3*R0; lam=(1-t0**2/12)/s.z; R1=iv.sqrt(iv.mpf(3))*R0; s.I1=hi(R1/(2*PI**2*lam)); s.I2=hi(R1**2/(4*PI**2*iv.sqrt(lam))); s.V0=hi((R0/PI)**3)
        s.det=iv.mpf(int(det((V.T@V).tolist())))/s.z**3; s.pair=True
    def counting(s,eta0):                                             # omega<=eta0 gives |v.p|<=t0 for all bonds, so omega>=(p.Mp)(1-t0^2/12)
        t0=iv.mpf(hi(PI/2)); x=1-iv.mpf(eta0)*s.nv; assert lo(x)>0; t=t0
        for _ in range(60): t=t+(iv.cos(t)-x)/iv.sin(t)               # Newton from the right for cos t=x
        t=iv.mpf(hi(t))+q_(1,10**9); assert hi(iv.cos(t))<lo(x) and hi(3*t)<lo(2*PI-t); return 4*PI/3/(8*PI**3)/iv.sqrt(s.det)/(1-t**2/12)**1/iv.sqrt(1-t**2/12)

NU=(.08,.15,.25,.4,.6,.8,1.)
def box(L,r1,r2,w1,w2,s,T,eta,steps=3,goal=1e-4):
    """lower bound of (left side - right side)/(eta r) for all r in [r1,r2], w=y+tau/(z r^2) in [w1,w2], y<=1, at temperature T(r)"""
    R1,R2=iv.mpf(r1),iv.mpf(r2); Th=hi(T(R2)/L.zT); er=hi(ent(R1)/R1); y2=min(1.,w2); E=r2*(1-r2*(1-y2))*UP; zl,zu=(1-2*r2)*DN,(1-2*r1)*UP; slo,shi=s*DN,s*UP
    g0=(1/(slo*(1-r2)) if L.boot else (1-r1*(1-y2))/(slo*(1-r2)))*UP; g=g0; mass=r2*(1-slo*(1-r2))*UP; best=-9.
    M1=2*E+4*(r2*E if L.boot else E*E); I0=(.5*math.sqrt(g0*(M1+zu*r2*(1+w2)))*L.I2+Th*g0*L.I1)*UP
    I0+=(.5*zu*math.sqrt(g0)*(hi(PI*L.u0**2) if L.boot else L.V0))*UP   # mass of the bound over the central square / cube
    for it in range(steps+1 if L.boot else 1):
        a=None
        for v in (NU if zu>0 else (1.,)):
            m=2*E+(4*r2*E if L.boot else 4*E*E*L.ca)+zu*r2*(v+w2/v); x=np.maximum(np.sqrt(g*(m/L.om+zu*zu))*UP-zl,0.)
            a=x if a is None else (np.minimum(a,x) if L.boot else np.where(x.sum(0)<a.sum(0),x,a))
        aw=(.5*a+Th*g/L.om)*L.w*(1. if L.boot else .5)*UP
        for e in eta:
            left=e*(1-shi*(1-r1))-r2-Th*er+r1*w1-1e-12; right=(float(np.sum(np.maximum(e-L.om,0)*aw))*UPS+e*I0)/r1*UP; best=max(best,(left-right)/e-1e-12)
        if not L.boot or it==steps or best>goal: break
        X=np.empty(len(L.rho))
        for i in range(len(X)): X[i]=min(al*mass+float(np.dot(aw,np.maximum(L.LA[i]-al,0)))*UPS+I0*max(L.LA0[i]-al,0)*UP for al in L.LA0[i]*np.array([.02,.05,.08,.12,.17,.23,.3,.4,.5,.65]))*UP
        g=np.minimum(g0,(1+X[L.ix]/(slo*(1-r2)*r1)/L.om)*UP)
    return best
def small(L,th,s,etas=(.02,.03,.05,.08)):
    """the inequality for all 0<r<=r0 at once; returns (margin,c)"""
    P=L.P; r0=L.r0; s=iv.mpf([s*DN,s*UP]); q=iv.mpf(th*UP)/L.zT*iv.exp(iv.log(iv.mpf(2))/P); mb=10*q; D0=1/(s*(1-r0)); C0=(iv.sqrt(D0)-1)/2+r0; pw=lambda x,a:iv.exp(a*iv.log(x)); best=(-9.,0.); e1=pw(r0,1-1/iv.mpf(P))
    for eta0 in etas:
        n=L.counting(eta0)
        for k in range(6,60):
            c=q_(k,20)
            if hi(c*pw(r0,1/iv.mpf(P)))>eta0: break
            R=n*P*(C0*pw(c,P+1)/(P*(P+1))+iv.sqrt(D0*((4+4*r0)*e1+mb))/2*pw(c,P+q_(1,2))/((P-q_(1,2))*(P+q_(1,2)))+q*D0*pw(c,P)/((P-1)*P)); best=max(best,(lo(c*(1-s)-e1-mb-R),k/20))
    return best
CASES={'sq':('0.4',.4,.25,lambda:Plane(0)),'tri':('0.5',.5,.25,lambda:Plane(1)),'fcc':('0.12',.12,.3,lambda:Space('fcc')),'bcc':('0.03',.03,.3,lambda:Space('bcc'))}
def cover(L,T,eta,s,r_edges,goal,stop=(1e-3,2e-3)):
    """subdivides until every box is proved; the end points of the boxes are shared exactly"""
    out=[]
    for r1,r2 in zip(r_edges[:-1],r_edges[1:]):
        wm=hi(1+T(iv.mpf(r2))/L.zT*ent(iv.mpf(r1))/iv.mpf(r1)**2); ws=[0.,.06,.2,.5,wm]; st=[(r1,r2,a,b) for a,b in zip(ws[:-1],ws[1:])]
        while st:
            b=st.pop(); m=box(L,*b,s,T,eta,goal=max(goal,1e-4))
            if m>goal: out.append((*b,m)); continue
            a1,a2,a,c=b
            if a2-a1<stop[0] and c-a<stop[1]: return out,(b,m)
            if (a2-a1)/a1>.3*(c-a): q=.5*(a1+a2); st+=[(q,a2,a,c),(a1,q,a,c)]
            else: q=.5*(a+c); st+=[(a1,a2,q,c),(a1,a2,a,q)]
    return out,None
def entropy_term(L,T,r0):                                              # largest tau/(z r)=T(r) s(r)/(z r) for r0<=r<=1/2, on a fine partition
    e=np.geomspace(r0,.5,1500); e[0]=r0; e[-1]=.5; return max(hi(T(iv.mpf(float(b)))/L.zT*ent(iv.mpf(float(a)))/iv.mpf(float(a))) for a,b in zip(e[:-1],e[1:]))
def covered(boxes,r0,T,L):                                            # independent test that the boxes cover the region
    B=np.array(boxes); cut=np.unique(B[:,:2]); ok=cut[0]<=r0 and cut[-1]>=.5
    for a,b in zip(cut[:-1],cut[1:]):
        J=B[(B[:,0]<=a)&(B[:,1]>=b)]; J=J[np.argsort(J[:,2])]; top=0.
        for x in J:
            if x[2]>top: ok=False
            top=max(top,x[3])
        ok&=top>=hi(1+T(iv.mpf(b))/L.zT*ent(iv.mpf(a))/iv.mpf(a)**2)
    return bool(ok)
def run(nm,L=None):
    t0=time.time(); ths,th,s,mk=CASES[nm]; L=L or mk(); T=law(th*UP,L.P); r0=lo(L.r0)*(1-1e-15)
    if L.boot: eta=[.012,.016,.022,.03,.04,.05,.06,.075,.1,.125,.15,.175,.2,.225,.25]+[.3+.05*k for k in range(21)]; ed=list(np.geomspace(r0,.35,42))+list(np.linspace(.35,.5,13)[1:]); goal=1e-4
    else: eta=list(np.geomspace(.01,.2,16))+[.25+.05*k for k in range(23)]; ed=list(np.geomspace(r0,.35,40))+list(np.linspace(.35,.5,16)[1:]); goal=2e-5
    ed=[float(x) for x in ed]; ed[0]=r0; print('START A',nm,'cells',len(L.w),'z in [%.12f, %.12f]'%(lo(L.zT),hi(L.zT)),'smallest omega bound %.2e'%L.om.min(),flush=True)
    B,bad=cover(L,T,eta,s,ed,goal); sm=small(L,th,s); full=bad is None and covered(B,r0,T,L); less=covered(B[:len(B)//2]+B[len(B)//2+1:],r0,T,L) if B else None
    tm=entropy_term(L,T,r0); om=L.ommax if L.boot else 0.; ok=full and sm[0]>0 and not less and tm<.07 and om<1.35; print('A %s: tau/(z r) <= %.4f%s'%(nm,tm,', omega <= %.4f'%om if L.boot else ''))
    print('A %s: T<=%s f^(1/%s)/(1+0.1 ln(1/f)): n_0 >= %s rho(1-rho) %s, %d boxes, region covered %s (with one box removed: %s), smallest margin %.2e; all r<=%s at once: margin %.3f with c=%.2f; %d s'%(nm,ths,'2' if L.boot else '1.5',s,'PROVED' if ok else 'NOT PROVED %s'%(bad,),len(B),full,less,min([b[4] for b in B] or [-9]),'0.0005' if L.boot else '0.002',*sm,time.time()-t0),flush=True)
    return ok,B,L
if __name__=='__main__':
    todo=[a for a in sys.argv[1:]] or ['sq','tri','fcc','bcc']; good=True
    for nm in todo:
        good&=run(nm)[0]
    print('RESULT A',' '.join(todo),'OK' if good else 'FAIL'); sys.exit(0 if good else 1)

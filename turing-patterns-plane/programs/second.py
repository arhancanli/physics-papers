#!/usr/bin/env python3
# SECOND PROGRAM, written separately from exist.py, near0.py and stab.py.  Existence (exact integers) and Bloch stability (midpoint-radius matrices, P from eigenvectors,
# polar cells, positivity by congruence and row sums) of a hexagon (lat 0) or stripe (lat 1) solution of the Lengyel-Epstein model.
# usage: second.py exist SOL.npz DATA.npz | cells DATA.npz rho0 [hi] | origin DATA.npz rho0 KN KE KR kappa m
import sys,time,math,resource,numpy as np
from fractions import Fraction as Fr
EPS=2.0**-52; T0=time.time()
g_=lambda n: (n+8)*EPS                                                        # bound for a sum of n products, generous by a factor 2
a_,c_,d_,S_=Fr(16),Fr(3,5),Fr(107,100),Fr(301)
c,d,Sg=0.6,1.07,301.0
UP=1+1e-12
# ---------------------------------------------------------------- lattice
def shell(K,lat):
    L=[]
    for j in range(-2*K,2*K+1):
        if lat and j: continue
        for i in range(-2*K,2*K+1):
            n=i*i+i*j+j*j
            if n<=K*K: L.append((n,j,i))
    L.sort(); return np.array([(i,j) for n,j,i in L]),np.array([n for n,j,i in L],float)
def images(i,j,lat):
    if lat: return {(i,j),(-i,-j)}
    s=set()
    for x,y in ((i,j),(j,i)):
        for _ in range(6): s.add((x,y)); x,y=-y,x+y
    return s
# ---------------------------------------------------------------- exact trigonometric polynomials: integer coefficients times 2^-e
from flint import fmpz_poly
class X:
    W=1<<11
    def __init__(o,p,r,e,lat): o.p,o.r,o.e,o.lat=p,r,e,lat
    @staticmethod
    def of(D,lat,e=84):
        r=max(max(abs(i),abs(j)) for i,j in D); n=(2*r+1) if lat else (2*r+1)*X.W; v=[0]*n
        for (i,j),x in D.items():
            y=Fr(x)*2**e; v[(i+r)+(0 if lat else (j+r)*X.W)]=int(y) if y.denominator==1 else round(y)
        return X(fmpz_poly(v),r,e,lat)
    def sh(o,r,e): 
        k=r-o.r; return o.p*fmpz_poly([0]*(k*(1 if o.lat else 1+X.W))+[1])*(1<<(e-o.e))
    def __mul__(o,q):
        if not isinstance(q,X): return X(o.p*int(q),o.r,o.e,o.lat)
        assert 2*(o.r+q.r)<X.W; return X(o.p*q.p,o.r+q.r,o.e+q.e,o.lat)
    def __add__(o,q): r,e=max(o.r,q.r),max(o.e,q.e); return X(o.sh(r,e)+q.sh(r,e),r,e,o.lat)
    def __sub__(o,q): return o+q*(-1)
    def items(o):
        for n,x in enumerate(o.p.coeffs()):
            x=int(x)
            if x: yield (n%X.W-o.r if not o.lat else n-o.r),(0 if o.lat else n//X.W-o.r),x
    def norm(o): return Fr(sum(abs(int(x)) for x in o.p.coeffs()),1<<o.e)
def F(x): return float(x)*(1+4*EPS)
def exist(sol,out,KN,KM):
    Z=np.load(sol); lat=int(Z['lat']); k2=Fr(int(Z['k2'][0]),int(Z['k2'][1])); X.W=4096 if lat else 720
    full=lambda m,x: {z:float(y) for (i,j),y in zip(m.tolist(),x.tolist()) for z in images(i,j,lat)}
    DU,DV,DW=full(Z['m'],Z['u']),full(Z['m'],Z['v']),full(Z['mw'],Z['w']); u,v,w=[X.of(D,lat) for D in (DU,DV,DW)]; one=X.of({(0,0):1},lat)
    y=w*(one*2-(one+u*u)*w); D={(i,j):Fr(x,1<<y.e) for i,j,x in y.items() if (i,j) in DW}; w=X.of(D,lat); del y,D
    rho=(one-(one+u*u)*w).norm(); nu,nv,nw=u.norm(),v.norm(),w.norm(); ew=nw*rho/(1-rho); uv=u*v; f=uv*w; ef=uv.norm()*ew; ww=w*w
    A=v*(ww*2-w); eA=nv*(4*nw*ew+2*ew*ew+ew); B=u*w; eB=nu*ew; ef2=0; nA=A.norm()+eA; nB=B.norm()+eB; nn=lambda i,j: i*i+i*j+j*j
    # residuals times 100 to stay in integers:  100 r1 = -100 k2 n u + 1600 - 60 u - 400 f ; 100 r2 = -107 k2 n v + 60 u - 100 f   (k2 = p/q: multiply by q too)
    p,q=k2.numerator,k2.denominator
    lap=lambda Y,fac: X.of({(i,j):Fr(-fac*p*nn(i,j)*x,1<<Y.e) for i,j,x in Y.items()},lat,e=Y.e)
    r1=lap(u,100)+one*(1600*q)-u*(60*q)-f*(400*q); r2=lap(v,107)+u*(60*q)-f*(100*q); den=100*q
    print('l1: u %.4f v %.4f w %.4f A %.4f B %.4f rho %.1e residual %.2e %.2e'%tuple(map(float,(nu,nv,nw,nA,nB,rho,r1.norm()/den,r2.norm()/den))),flush=True)
    RT=2*KM+2*KN; dic=lambda Y: {(i,j):x/(1<<Y.e) for i,j,x in Y.items()}
    fA,fB=dic(A),dic(B); reps=[]; seen=set(); m,nq=shell(KM,lat)
    for (i,j),z in zip(m.tolist(),nq):
        if (i,j) in seen: continue
        im=images(i,j,lat); seen|=im; reps.append(((i,j),sorted(im),z*F(k2)))
    N=[r for r in reps if nn(*r[0])<=KN*KN]; n,M=len(N),len(reps); sz=np.array([len(r[1]) for r in reps],float); qq=np.array([r[2] for r in reps])
    Mt=lambda t: np.array([[math.fsum(t.get((r[0][0]-x,r[0][1]-y),0.) for x,y in s[1]) for s in reps] for r in N])
    MA,MB=Mt(fA),Mt(fB); I=np.eye(n,M); J=np.block([[-4*MA-(qq+c)*I,-4*MB],[c*I-MA,-MB-d*qq*I]]); idx=np.r_[np.arange(n),M+np.arange(n)]; Ai=np.linalg.inv(J[:,idx])
    w1=np.r_[sz[:n],sz[:n]]; w2=np.r_[sz,sz]; E=np.zeros((2*n,2*M)); E[np.arange(2*n),idx]=1; E=abs(E-Ai@J)+g_(2*n+4)*(abs(Ai)@abs(J)); colN=(w1@E)/w2*UP
    nAi=float(((w1@abs(Ai))/w1).max())*UP; nop=max(nAi,1/(F(k2)*KN*KN)*UP)
    sA=sum(abs(x) for x in fA.values())*UP; sB=sum(abs(x) for x in fB.values())*UP; arr=lambda t: (np.array(list(t.keys())),np.array([abs(x) for x in t.values()]))
    (kA,xA),(kB,xB)=arr(fA),arr(fB)
    def outsum(g,k,x): i,j=k[:,0]+g[0],k[:,1]+g[1]; z=i*i+i*j+j*j; h=z>KN*KN; return float((x[h]/z[h]).sum())/F(k2)*UP
    k4=(4+1/d)*UP; Z1=0.
    for t in range(2*M):
        r=reps[t%M]; ina=t%M<n
        if ina: e=k4*outsum(r[0],*((kA,xA) if t<M else (kB,xB)))
        else: e=((c+c/d+k4*sA) if t<M else k4*sB)/(F(k2)*KN*KN)*UP
        Z1=max(Z1,colN[t]+e)
    gap=(KM-KN)**2; far=lambda t: sum(abs(x) for (i,j),x in t.items() if nn(i,j)>=gap)*UP
    Z1=max(Z1,nop*5*far(fA)+(c+c/d+k4*sA)/(F(k2)*KN*KN)*UP,nop*5*far(fB)+k4*sB/(F(k2)*KN*KN)*UP)+5*nop*F(eA+eB)
    t1=dic(r1);t2=dic(r2); y=np.array([t1.get(r[0],0.)/den for r in N]+[t2.get(r[0],0.)/den for r in N]); rest=sum(abs(x)/nn(i,j) for (i,j),x in t1.items() if nn(i,j)>KN*KN)+sum(abs(x)/nn(i,j) for (i,j),x in t2.items() if nn(i,j)>KN*KN)/d
    Y=float(w1@(abs(Ai@y)+g_(2*n)*(abs(Ai)@abs(y))))*UP+rest/den/F(k2)*UP+5*nop*F(ef)
    rs=Fr(1,2**24); W=nw/(1-rho-nw*(2*nu*rs+rs*rs)); dw=ew+W*(nw+ew)*(2*nu*rs+rs*rs); f3=ww*(one*2-w*8); nuv=uv.norm(); lo=lambda Y,R_: (lambda D_: (X.of(D_,lat),Y.norm()-sum(abs(x) for x in D_.values())+Fr(len(D_),1<<84)))({(i,j):Fr(x,1<<Y.e) for i,j,x in Y.items() if max(abs(i),abs(j))<=R_})
    del uv,f3; (wl,el),(ul,eu),(vl,ev_)=lo(w,32),lo(u,28),lo(v,28); guu=((ul*vl)*(wl*wl)*(one*2-wl*8)).norm()+(eu*nv+nu*ev_)*nw*nw*(2+8*nw)+nuv*(2*nw*el*(2+8*nw)+8*nw*nw*el)
    guu+=(nu+nv+rs)*rs*W*W*(2+8*W)+(nu+rs)*(nv+rs)*(2*W*dw*(2+8*W)+8*W*W*dw); guv=(ww*2-w).norm()+(4*W+1)*dw; Z2=5*nop*F(guu+2*guv)
    dis=(1-Z1)**2-2*Y*Z2; r=(2*Y/((1-Z1)+math.sqrt(dis)))*(1+1e-9) if dis>0 else 1; ok=dis>0 and Y+Z1*r+Z2*r*r/2<r*(1-1e-12) and r<F(rs) and Z1+Z2*r<1
    print('block %d of %d orbits, |A_N| %.3f, Y %.2e Z1 %.4f Z2 %.2e radius %.3e'%(n,M,nAi,Y,Z1,Z2,r))
    R=100 if lat else 76; TA=np.zeros((2*R+1,2*R+1));TB=TA.copy(); lost=[0.,0.]
    for q_,(t,H) in enumerate(((fA,TA),(fB,TB))):
        for (i,j),x in t.items():
            if max(abs(i),abs(j))<=R: H[i+R,j+R]=x
            else: lost[q_]+=abs(x)
    eAt=F(eA)+F(guu+guv)*r+lost[0]*UP+2*EPS*sA; eBt=F(eB)+F(guv)*r+lost[1]*UP+2*EPS*sB
    df=F(ef)+(sA+F(eA)+F(guu+guv)*r)*r+(sB+F(eB)+F(guv)*r)*r; Lu=(c*r+4*df+F(r1.norm())/den)*UP; Lv=((c*r+df+F(r2.norm())/den)/d)*UP
    np.savez(out,A=TA,B=TB,eA=eAt,eB=eBt,r=r,Lu=Lu,Lv=Lv,lat=lat,k=math.sqrt(F(k2)),um=np.array(list(DU)),uu=np.array(list(DU.values())),vv=np.array([DV[z] for z in DU]))
    print('RESULT second-exist %s radius %.3e errors A %.1e B %.1e time %.0f rss %.0f'%('PASS' if ok else 'FAIL',r,eAt,eBt,time.time()-T0,rss()))
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
# ---------------------------------------------------------------- midpoint-radius matrices
class MR:
    def __init__(o,m,r=None): o.m=m; o.r=np.zeros_like(m) if r is None else r
    def __add__(o,q): m=o.m+q.m; return MR(m,(o.r+q.r+EPS*abs(m))*UP)
    def scale(o,x): return MR(o.m*x,(o.r*abs(x)+EPS*abs(o.m*x))*UP)
    def T(o): return MR(o.m.T,o.r.T)
    def sym(o): return MR((o.m+o.m.T)/2,((o.r+o.r.T)/2+EPS*abs(o.m+o.m.T))*UP)
    def __matmul__(o,q):
        m=o.m@q.m; aq=abs(q.m); r=abs(o.m)@(q.r+g_(o.m.shape[1])*aq)
        if o.r.any(): r=r+o.r@(aq+q.r)
        return MR(m,r*UP+1e-290)
def pos(F_,rad2):                                                             # F_ (MR, symmetric) minus ball of radius rad2 in operator norm is positive definite
    try: C=np.linalg.cholesky(F_.m)
    except np.linalg.LinAlgError: return False
    R=np.linalg.inv(C).T; n=len(R); G=MR(R.T)@(F_@MR(R)); e=(abs(G.m-np.eye(n))+G.r).sum(1).max()*UP; q=float((R*R).sum())*UP if rad2>0 else 0.
    if rad2*q>=.5: q=(abs(R).sum(0).max()*abs(R).sum(1).max())*UP
    return bool(np.isfinite(e)) and e+rad2*q<1
class Bl:
    def __init__(o,f):
        Z=np.load(f); o.Z=Z; o.lat=int(Z['lat']); o.k=float(Z['k']); o.A,o.B=Z['A'],Z['B']; o.R=(len(o.A)-1)//2; r=np.arange(-o.R,o.R+1); i,j=r[:,None],r[None,:]; o.dist=np.sqrt(np.maximum(i*i+i*j+j*j,0.))
        o.sA,o.sB=abs(o.A).sum()*UP,abs(o.B).sum()*UP; o.eA,o.eB=float(Z['eA'])+8*EPS*o.sA,float(Z['eB'])+8*EPS*o.sB
        # Lam: sup over the plane of the largest eigenvalue of the symmetric form [[-c-4A, (c-A-4B)/2],[., -B]] relative to diag(1,d)
        n=384; x=2*np.pi*np.arange(n)/n; C=np.cos(np.outer(r,x)); Sn=np.sin(np.outer(r,x)); val=lambda H: C.T@(H@C)-Sn.T@(H@Sn); a,b=val(o.A),val(o.B)
        p,q,t=-c-4*a,-b/d,(c-a-4*b)/2/math.sqrt(d); w=(abs(i)+abs(j))*math.pi/n; va,vb=(abs(o.A)*w).sum()+o.eA+1e-10,(abs(o.B)*w).sum()+o.eB+1e-10
        o.Lam=float(np.maximum((p+q)/2+np.hypot((p-q)/2,t),-9).max())+4.5*va+3*vb+1e-9
    def far(o,K): h=o.dist>K; return abs(o.A[h]).sum()*UP+o.eA,abs(o.B[h]).sum()*UP+o.eB
    def tab(o,x,y):
        i,j=x[:,0][:,None]-y[:,0],x[:,1][:,None]-y[:,1]; h=np.maximum(abs(i),abs(j))<=o.R; i=np.where(h,i,0)+o.R; j=np.where(h,j,0)+o.R; return o.A[i,j]*h,o.B[i,j]*h
    def mat(o,x,y):                                                           # M between mode lists, unscaled variables, relative rounding only
        A,B=o.tab(x,y); I=(x[:,0][:,None]==y[:,0])&(x[:,1][:,None]==y[:,1]); m=np.block([[-4*A-c*I,-4*B],[Sg*(c*I-A),-Sg*B]]); return MR(m,4*EPS*np.block([[4*abs(A)+c*I,4*abs(B)],[Sg*(c*I+abs(A)),Sg*abs(B)]]))
    def xy(o,x): return o.k*(x[:,0]+.5*x[:,1]),o.k*(math.sqrt(3)/2*x[:,1])
def certificate(o,xi,verts,KN,KT,theta=3.,nc=None,rank=None,m=0.,want=False):
    """-Re<V,P(L_{xi+delta}-rank)V> >= m |V|_H^2 for delta in the convex hull of verts; H = (|G+xi|^2+1) diag(1,d); |V|^2 with weight diag(1,1/301) on the tail"""
    ml,_=shell(KT,o.lat); X_,Y_=o.xy(ml); nn=(ml[:,0]**2+ml[:,0]*ml[:,1]+ml[:,1]**2); n=int((nn<=KN*KN).sum()); N,T=ml[:n],ml[n:]; gx,gy=X_[:n]+xi[0],Y_[:n]+xi[1]; q=gx*gx+gy*gy
    M=o.mat(N,N); DD=np.r_[np.ones(n),np.full(n,Sg*d)]; Q=np.r_[q,q]; L=M+MR(np.diag(-DD*Q),np.diag(8*EPS*DD*(Q+1)))
    if rank is not None: L=L+(MR(rank[0])@MR(rank[1].T)).scale(-1.)
    w,S=np.linalg.eig(L.m); wt=np.r_[np.ones(n),np.full(n,1/Sg)]; S=S/np.sqrt((abs(S)**2*wt[:,None]).sum(0)); Si=np.linalg.inv(S); om=np.ones(2*n)
    H=np.r_[q+1,d*(q+1)]
    if nc: om[np.argsort(-w.real)[:nc]]=theta
    K_=np.diag(om) if rank is None else -2*(S.conj().T@(H[:,None]*S))/(w.conj()[:,None]+w[None,:])      # second case: Lyapunov equation with right side -2H, solved in the eigenbasis
    P=(Si.conj().T@K_@Si).real
    if rank is not None: at={tuple(z):i for i,z in enumerate(N.tolist())}; jn=np.array([at[(-x,-y)] for x,y in N.tolist()]); jn=np.r_[jn,n+jn]; P=(P+P[jn][:,jn])/2       # even in G exactly
    P=(P+P.T)/2; hh=1/np.sqrt(H); rho=max(math.hypot(*v) for v in verts)*UP
    a=(MR(P)@L).sym().scale(-1.); tq=(X_[n:]+xi[0])**2+(Y_[n:]+xi[1])**2; ql=tq-2*rho*np.sqrt(tq); wdP=float(np.sqrt(((hh[:,None]*P)**2).sum()))*UP; 
    er=4*o.eA+4*o.eB; ev=Sg*(o.eA+o.eB); col=lambda K: float(np.sqrt(((hh[:,None]*P)[:,K]**2).sum()))*UP; pu,pv=col(slice(0,n)),col(slice(n,2*n)); th=(pu*er+pv*ev+5*(o.eA+o.eB))*1.01     # table errors, |h|,|k| <= |V|_H
    t=ql-o.Lam-th-m*(ql+1); z=(o.k*KT*(1-1e-12)-math.hypot(*xi)-rho); t2=z*z-o.Lam-th-m*(z*z+1)
    if t.min()<=0 or z<=0 or t2<=0: return dict(ok=False,why='tail')
    acc=np.zeros((2*n,2*n)); arad=acc.copy()
    for i in range(0,len(T),200):
        Tj=T[i:i+200]; tj=t[i:i+200]; h=len(Tj); cs=np.r_[1/np.sqrt(tj),1/np.sqrt(d*tj)]; up=o.mat(N,Tj); lo=o.mat(Tj,N); pt=np.r_[np.ones(h),np.full(h,1/Sg)]
        C=(MR(P)@MR(up.m*cs,up.r*cs*UP+2*EPS*abs(up.m)*cs))+MR(lo.m.T*pt*cs,(lo.r.T+4*EPS*abs(lo.m.T))*pt*cs*UP); C=C.scale(.5); CC=C@C.T(); acc+=CC.m; arad+=CC.r+EPS*abs(acc)*2
    a=a+MR(-(acc+acc.T)/2,(arad+arad.T)/2*UP); hs=np.outer(hh,hh); sc=lambda Y: MR(Y.m*hs,(Y.r*hs+4*EPS*abs(Y.m)*hs)*UP); a=sc(a)
    sn=np.minimum(np.sqrt(nn[:n]).astype(int),KN); PH_=(hh[:,None]*P)**2; e3=0.                       # beyond KT, shell by shell
    for z_ in set(sn.tolist()): fa,fb=o.far(KT-z_-1); y_=sn==z_; e3+=math.sqrt(PH_[:,:n][:,y_].sum())*(4*fa+4*fb)+math.sqrt(PH_[:,n:][:,y_].sum())*Sg*(fa+fb)+(5*fa+5*fb)*hh[:n][y_].max()
    e3=(e3/2/math.sqrt(t2)*UP)**2; rad=2*th+e3+m
    lin=[sc(MR(P*(DD*2*g),6*EPS*abs(P)*(DD*2*(abs(g)+1))).sym()) for g in (np.r_[gx,gx],np.r_[gy,gy])]; quad=sc(MR(P*DD,2*EPS*abs(P)*DD).sym())
    ok=pos(MR(P),0.)
    for v in verts:
        for s in ((0.,rho*rho) if rho>0 else (0.,)):
            if not ok: break
            ok=pos(a+lin[0].scale(v[0])+lin[1].scale(v[1])+quad.scale(s),rad)
    R=dict(ok=ok,why='' if ok else 'positivity',rad=rad,e3=e3)
    if want: R.update(P=P,H=H,lin=lin,quad=quad,n=n,pu=pu,pv=pv,a=a)
    return R
def cells(f,rho0,hi=1e9):
    o=Bl(f); q=1.25; nth=8 if o.lat else 3; top=math.pi/2 if o.lat else math.pi/6; rmax=(math.sqrt(o.Lam+1e-3+5*(o.eA+o.eB)*Sg)+.01) if o.lat else o.k/math.sqrt(3)*(1+1e-9); r=rho0*(1-1e-9); todo=[]
    rmax=min(rmax,hi*(1+1e-9)); print('Lam %.4f rmax %.4f'%(o.Lam,rmax),flush=True)
    while r<rmax: R=min(r*q,rmax*(1+1e-9)); todo+=[(r,R,top*i/nth,top*(i+1)/nth) for i in range(nth)]; r=R
    good=bad=0
    while todo and bad<4:
        r1,r2,t1,t2=todo.pop(); hw=(t2-t1)/2; ro=r2/math.cos(hw)*(1+1e-12); V=[(R*math.cos(t),R*math.sin(t)) for R in (r1*(1-1e-12),ro) for t in (t1-1e-12,t2+1e-12)]
        if min(x for x,y in V)>o.k/2*(1+1e-9): continue
        x0,y0=[sum(v[i] for v in V)/4 for i in (0,1)]; ve=[(x-x0,y-y0) for x,y in V]; R0=math.hypot(x0,y0)/o.k; ok=False
        for KN,KT in (((22,66),(30,76)) if o.lat else ((9,33),(11,35),(13,38))[(0 if R0>.12 else 1 if R0>.045 else 2):]):
            for th in ((3.,8.) if o.lat and R0<.33 else (1.,) if o.lat else (6.,12.)):
                s=certificate(o,(x0,y0),ve,KN,KT,theta=th,nc=2 if not o.lat else 1 if R0<.33 else None); ok=s['ok']
                if ok: break
            if ok: break
        if ok: good+=1; print('OK %.6f %.6f %.5f %.5f KN %d rad %.1e t %.0f'%(r1,r2,t1,t2,KN,s['rad'],time.time()-T0),flush=True)
        elif (r2-r1)/r1<.004: bad+=1; print('FAIL %.6f %.6f %.5f %.5f %s'%(r1,r2,t1,t2,s['why']),flush=True)
        elif r1*(t2-t1)>1.3*(r2-r1): u=(t1+t2)/2; todo+=[(r1,r2,t1,u),(r1,r2,u,t2)]
        elif (r2-r1)>1.3*r1*(t2-t1): u=(r1+r2)/2; todo+=[(r1,u,t1,t2),(u,r2,t1,t2)]
        else: u,z=(t1+t2)/2,(r1+r2)/2; todo+=[(r1,z,t1,u),(r1,z,u,t2),(z,r2,t1,u),(z,r2,u,t2)]
    print('RESULT second-cells %s good %d bad %d from %g to %.6g time %.0f rss %.0f'%('PASS' if not bad else 'FAIL',good,bad,rho0,rmax,time.time()-T0,rss()))
def origin(f,rho0,KN,KE,KR,kap=2.,m=.5):
    """|xi| <= rho0: V = (Phi + chi_xi) alpha + W, <Psi,W>=0; energy |alpha|^2 + mu <W,PW>; the constants in the norms |.|_H and its dual |.|_*"""
    o=Bl(f); nc=1 if o.lat else 2; ER,q0=shell(KR,o.lat); ne=int((q0<=KE*KE).sum()); n=int((q0<=KN*KN).sum()); nr=len(ER); E=ER[:ne]; gx,gy=o.xy(ER); g=[gx,gy]; q=gx*gx+gy*gy; Z=o.Z
    two=lambda a,b: np.r_[a,b]; DD=two(np.ones(nr),np.full(nr,Sg*d)); H=two(q+1,d*(q+1)); ie=two(np.arange(ne),nr+np.arange(ne)); ii=two(np.arange(n),ne+np.arange(n)); W_=two(np.ones(nr),np.full(nr,1/Sg))
    U={tuple(z):(x,y) for z,x,y in zip(Z['um'].tolist(),Z['uu'],Z['vv'])}; uv=np.array([U.pop(tuple(z),(0.,0.)) for z in E.tolist()]); k2=o.k**2*UP
    cut=[sum(abs(x[i])*(1+k2*(z[0]**2+z[0]*z[1]+z[1]**2)) for z,x in U.items()) for i in (0,1)]; r=float(Z['r']); dPh=math.sqrt(nc)*math.hypot(r+float(Z['Lu'])+cut[0],math.sqrt(d)*(r+float(Z['Lv'])+cut[1]))*UP+1e-14      # |Phi - Phibar|_H
    Ph=np.stack([two(g[j][:ne]*uv[:,0],g[j][:ne]*uv[:,1]) for j in range(nc)],1); at={tuple(z):i for i,z in enumerate(E.tolist())}; mi=np.array([at[(-a,-b)] for a,b in E.tolist()]); mi=two(mi,ne+mi)
    # floating point solves: block inverse on KN, diagonal outside, residual correction by convolution
    L0=o.mat(E[:n],E[:n]).m-np.diag((DD[ie]*two(q[:ne],q[:ne]))[ii]); w,S=np.linalg.eig(L0.T); S=S[:,np.argsort(abs(w))[:nc]]; S=np.linalg.qr(np.c_[S.real,S.imag])[0][:,:nc] if abs(S.imag).max()>1e-9 else S.real
    Pn=Ph[ii]; Sh=S@np.linalg.inv(Pn.T@S); a_n=mi[ii]; pos_={v:i for i,v in enumerate(ii.tolist())}; pn=np.array([pos_[v] for v in a_n.tolist()]); Sh=(Sh-Sh[pn])/2
    Bn=np.linalg.inv(L0-kap*Pn@Sh.T); nf=2*(2*KE+o.R)//2*2+8; fa,fb=np.zeros((nf,nf)),np.zeros((nf,nf)); rr=np.arange(-o.R,o.R+1)%nf; fa[np.ix_(rr,rr)]=o.A; fb[np.ix_(rr,rr)]=o.B; fa,fb=np.fft.rfft2(fa),np.fft.rfft2(fb); de=(DD[ie]*two(q[:ne],q[:ne]))[:,None]
    def cv(F,x): y=np.zeros((nf,nf)); y[E[:,0]%nf,E[:,1]%nf]=x; return np.fft.irfft2(np.fft.rfft2(y)*F,(nf,nf))[E[:,0]%nf,E[:,1]%nf]
    def ap(x,tr):
        y=np.empty_like(x)
        for j in range(x.shape[1]):
            h,k=x[:ne,j],x[ne:,j]
            if tr: s=-4*h-Sg*k; y[:,j]=two(-c*h+Sg*c*k+cv(fa,s),cv(fb,s))
            else: s=cv(fa,h)+cv(fb,k); y[:,j]=two(-c*h-4*s,Sg*(c*h-s))
        y-=de*x; y[ii]-=kap*(Sh@(Pn.T@x[ii]) if tr else Pn@(Sh.T@x[ii])); return y
    def solve(b,tr):
        x=np.zeros_like(b)
        for t in range(200):
            z=b-ap(x,tr); e=-z/np.maximum(de,1.); e[ii]=(Bn.T if tr else Bn)@z[ii]; x=x+e
            if abs(e).max()<1e-15*max(abs(x).max(),1e-3): break
        return x
    rhs=np.zeros_like(Ph); rhs[ii]=-kap*Sh; Ps=solve(rhs,True); Ps=(Ps-Ps[mi])/2; Gi=np.linalg.inv(Ph.T@Ps); Nn=[-2*DD*two(x,x) for x in g]; ch=[]
    for j in (0,1): x=solve(-Nn[j][ie][:,None]*Ph,False); ch.append((x+x[mi])/2)
    # rigorous residuals on KR
    emb=lambda x: (lambda y: (y.__setitem__(ie,x),y)[1])(np.zeros((2*nr,nc)))
    def resid(x,tr,b):
        y=MR(np.zeros((2*nr,nc)))
        for i in range(0,nr,150):
            R_=ER[i:i+150]; J=two(np.arange(i,i+len(R_)),nr+np.arange(i,i+len(R_))); M=o.mat(E,R_).T() if tr else o.mat(R_,E); z=M@MR(x); y.m[J]=z.m; y.r[J]=z.r
        D_=(DD*two(q,q))[:,None]*emb(x); b=emb(b); y.r+=8*EPS*(abs(y.m)+abs(D_)+abs(b)); y.m=y.m-D_+b; return y
    fro=lambda Y: float(np.sqrt(((abs(Y.m)+Y.r)**2).sum()))*UP; sE=np.minimum(np.sqrt(q0[:ne]).astype(int),KE); fr=[(lambda z:z[0]+z[1])(o.far(KR-s_-1)) for s_ in range(KE+1)]; far_=lambda x: sum(math.sqrt((x[two(sE==s_,sE==s_)]**2).sum())*fr[s_] for s_ in set(sE.tolist()))*UP      # rows beyond KR, shell by shell
    hd=1/np.sqrt(H)[:,None]; du=lambda Y: fro(MR(Y.m*hd,Y.r*hd*UP+3*EPS*abs(Y.m)*hd)); f2n=lambda x: float(np.sqrt((x*x).sum()))*UP
    rk=np.zeros_like(Ph); C_=MR(Sh)@(MR(Pn.T)@MR(Ps[ii])); rk[ii]=kap*(Sh-C_.m); y=resid(Ps,True,rk); y.r+=emb((lambda z:(z.__setitem__(ii,kap*C_.r+4*EPS*kap*abs(C_.m)),z)[1])(np.zeros_like(Ph))); rP=du(y)+(Sg+4)*far_(Ps)*1.01
    rP*=float(np.sqrt((Gi*Gi).sum()))*UP; Ps=Ps@Gi; Ps=(Ps-Ps[mi])/2
    ce=certificate(o,(0.,0.),[(0.,0.)],KN,KN+(44 if o.lat else 22),rank=(kap*Pn,Sh),m=m,want=True); print('form',ce['ok'],ce['why'],'modes',n,ne,nr,'residual Psi %.1e'%rP,flush=True)
    if not ce['ok']:
        h_=1/np.sqrt(ce['H']) if 'H' in ce else None
        print('smallest value of the form',float(np.linalg.eigvalsh(ce['a'].m).min()) if h_ is not None else None,'rad',ce.get('rad')); print('RESULT second-origin FAIL form'); return
    P=ce['P']; ia=two(np.arange(n),nr+np.arange(n)); PM=MR(P)
    def PA(x):                                                               # dual norm of P x, x on KR (MR)
        y=MR(W_[:,None]*x.m,(W_[:,None]*x.r+2*EPS*abs(W_[:,None]*x.m))*UP); z=PM@MR(x.m[ia],x.r[ia]); y.m[ia]=z.m; y.r[ia]=z.r; return du(y)
    hn=hd[ia][:,0]; opn=lambda dg: max(1.,float(np.sqrt((((hn[:,None]*P)*(dg[ia]*hn))**2).sum()))*UP); nN=math.hypot(opn(Nn[0]),opn(Nn[1])); nD=opn(DD); nP=opn(np.ones(2*nr))
    th=lambda x: (ce['pu']*4*(o.eA+o.eB)+ce['pv']*Sg*(o.eA+o.eB)+5*(o.eA+o.eB))*f2n(x)*1.01+5*far_(x)*1.01
    dch=[(PA(resid(ch[j],False,Nn[j][ie][:,None]*Ph))+th(ch[j])+nN*dPh)/m*UP for j in (0,1)]; dc=math.hypot(*dch); Hs=np.sqrt(H)[ie][:,None]; nch=[f2n(Hs*x) for x in ch]; nPh=f2n(Hs*Ph); De=DD[ie][:,None]
    M0=lambda x: MR(emb(x),8*EPS*abs(emb(x)))
    G=Ph.T@Ps-np.eye(nc); eg=f2n(G)+g_(2*ne)*f2n(Ph)*f2n(Ps)+f2n(Ps)*dPh+rP*nP/m*(nPh+dPh); assert eg<.4                                    # <Phi,Psi_e> = 1 + G; correction factor of Psi
    def dl(x,nu): b=f2n(hd[ie]*x); return (b+rP*nu/m)*(1+eg/(1-eg)),(rP*nu/m+(b+rP*nu/m)*eg/(1-eg))                                    # dual norm of x built from Psi, and its error
    p,ep=dl(Nn[0][ie][:,None]*Ps,nN); p0,e0=dl(De*Ps,nD); Q=[Ps.T@(De*Ph)-Ps.T@(Nn[j][ie][:,None]*ch[j]) for j in (0,1)]; eE=e0*(nPh+dPh)+p0*dPh+ep*(max(nch)+dc)+p*dc+g_(2*ne)*(f2n(De*Ps)*f2n(Ph)+f2n(Nn[0][ie][:,None]*Ps)*max(map(f2n,ch)))
    eL,eT=float(Q[0][0,0]),float(Q[1][0,0] if o.lat else Q[0][1,1]); print('e_L %.7f e_T %.7f error %.1e  off-diagonal %.1e'%(eL,eT,eE,0 if o.lat else abs(Q[0][0,1])+abs(Q[0][1,0])),flush=True)
    s0=s1=s2=0.; K_=48
    for t in range(K_//2):
        x,y=math.cos(2*math.pi*t/K_),math.sin(2*math.pi*t/K_); X_=x*ch[0]+y*ch[1]; Ee=np.array([[eL*x*x+eT*y*y]]) if o.lat else eT*np.eye(2)+(eL-eT)*np.outer((x,y),(x,y)); Nx=(x*Nn[0]+y*Nn[1])[ie][:,None]
        s0=max(s0,PA(M0(Nx*X_-De*Ph+Ph@Ee))+20*EPS*nP*(f2n(Hs*De*Ph)+nN*sum(nch))); s1=max(s1,PA(M0(X_))); s2=max(s2,PA(M0(De*X_-X_@Ee)))
    bz=UP/math.cos(3*math.pi/K_); nE=math.hypot(eL,eT)+eE; PPh=PA(M0(Ph))+nP*dPh; G0=s0*bz+nN*dc+nD*dPh+nP*dPh*nE+(PPh+nP*dPh)*2*eE; Pc=s1*bz+nP*dc; G1=s2*bz+(nD+nP*nE)*dc+Pc*2*eE
    ev=lambda M: np.linalg.eigvalsh(M.m); I=np.eye(2*n); n1=0.
    for j in range(10):                                                       # sup over directions, 10 of 20 equidistant ones, factor for degree 1
        x,y=math.cos(math.pi*j/10),math.sin(math.pi*j/10); l=ce['lin'][0].scale(x)+ce['lin'][1].scale(y); b=float(abs(ev(l)).max())*1.0005+1e-9; assert pos(MR(b*I+l.m,l.r+EPS*b*I),0.) and pos(MR(b*I-l.m,l.r+EPS*b*I),0.); n1=max(n1,b/math.cos(math.pi/20)*UP)
    n1=max(1.,n1); b=max(0.,-float(ev(ce['quad']).min()))*1.0005+1e-9; assert pos(MR(b*I+ce['quad'].m,ce['quad'].r+EPS*I),0.); n2=b
    Se=np.zeros_like(Ps); Se[ii]=Sh; fk=kap*PA(M0((lambda z:(z.__setitem__(ii,Pn),z)[1])(np.zeros_like(Ph))))*(f2n(hd[ie]*(Se-Ps))+rP*nP/m+EPS)
    print('p %.4f p0 %.4f PPhi %.3f Pchi %.3f G0 %.3f G1 %.3f n1 %.3f n2 %.3f fk %.1e dchi %.1e dPhi %.1e'%(p,p0,PPh,Pc,G0,G1,n1,n2,fk,dc,dPh),flush=True)
    sec=[(p*math.cos(i*math.pi/64),eL*math.cos((i+1)*math.pi/64)**2+eT*math.sin(i*math.pi/64)**2-eE) for i in range(32)] if o.lat else [(p,min(eL,eT)-eE)]
    def good(x):
        for pe,ee in sec:
            me=m-fk-x*n1-x*x*n2-x*(pe+x*p0)*(PPh+x*Pc)
            if me<=0 or ee<=0 or not any(((pe+u*x*x*G1)**2+(x*p0+u*x*G0)**2)*(1+1e-9)<4*ee*u*me for u in np.geomspace(1e-5,1e5,400)): return False
        return min(eL,eT)>eE
    xs=[x for x in np.geomspace(.001,.3,200) if good(x)]; print('largest admissible %.4f'%(max(xs) if xs else 0)); print('RESULT second-origin %s rho0 %g e_L %.6f e_T %.6f +- %.1e time %.0f rss %.0f'%('PASS' if good(rho0*(1+1e-9)) else 'FAIL',rho0,eL,eT,eE,time.time()-T0,rss()))
if __name__=="__main__":
    v=sys.argv[1:]
    if v[0]=='exist': exist(v[1],v[2],*[int(x) for x in v[3:5]])
    elif v[0]=='cells': cells(v[1],*[float(x) for x in v[2:4]])
    elif v[0]=='origin': origin(v[1],float(v[2]),*[int(x) for x in v[3:6]],*[float(x) for x in v[6:8]])

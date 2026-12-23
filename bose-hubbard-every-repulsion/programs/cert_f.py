# Program F.  Second proof of Proposition "certificate near one particle per site": program D (own momentum bins, own interval arithmetic with outward rounding, own choice of the free amplitudes),
# extended by the second Gram matrix (constants pi, r), by t above 1 (c0), and by trial states that may be used only up to a largest U.  It shares no code with program E and reads only the witnesses:
# the boxes, the parameters and the numbers of the trial states.  All trial energies are raised by EPS = 10^-5; trial_states.py and dimer_states.py prove that the true energies are at most 5*10^-6 above the table.
# usage: cert_f.py margin tree ...      environment: WORK (folder with b3.npy; receives the accepted boxes), SAMPLE=k (every k-th root box only), TREES (folder of the trees)
import sys,os,numpy as np
from fractions import Fraction as Fr
S=os.environ['WORK']+'/'; HERE=os.path.dirname(os.path.abspath(__file__))
u_=2.3e-16;t_=1e-300
class I:
    __slots__=('a','b');__array_ufunc__=None
    def __init__(s,a,b=None): s.a=np.asarray(a,float);s.b=s.a if b is None else np.asarray(b,float)
def dn(x): return x-np.abs(x)*u_-t_
def up(x): return x+np.abs(x)*u_+t_
def J_(x): return x if isinstance(x,I) else I(x)
def add(x,y): x,y=J_(x),J_(y);return I(dn(x.a+y.a),up(x.b+y.b))
def sub(x,y): x,y=J_(x),J_(y);return I(dn(x.a-y.b),up(x.b-y.a))
def mul(x,y):
    x,y=J_(x),J_(y);p=x.a*y.a;q=x.a*y.b;r=x.b*y.a;s=x.b*y.b;return I(dn(np.minimum(np.minimum(p,q),np.minimum(r,s))),up(np.maximum(np.maximum(p,q),np.maximum(r,s))))
def inv(y): y=J_(y);assert np.all(y.a>0);return I(dn(1/y.b),up(1/y.a))
def div(x,y): return mul(x,inv(y))
def rt(x): x=J_(x);assert np.all(x.a>=0);return I(np.maximum(dn(np.sqrt(x.a)),0),up(np.sqrt(x.b)))
def pos(x): return I(np.maximum(x.a,0),np.maximum(x.b,0))
def mx(x,y): x,y=J_(x),J_(y);return I(np.maximum(x.a,y.a),np.maximum(x.b,y.b))
def ssum(x): # sum over last axis with rounding pad
    n=x.a.shape[-1];e=n*1.2e-16*np.maximum(np.abs(x.a),np.abs(x.b)).sum(-1)*1.01;return I(dn(x.a.sum(-1)-e),up(x.b.sum(-1)+e))
for f,g in (('__add__',add),('__radd__',lambda x,y:add(y,x)),('__sub__',sub),('__rsub__',lambda x,y:sub(y,x)),('__mul__',mul),('__rmul__',mul),('__truediv__',div)): setattr(I,f,g)
TR=os.environ.get('TREES',HERE+'/trees_corner');d=3;T2=2*d;EPS=float(os.environ.get('EPS','1e-5'));B=np.load(S+os.environ.get('BINS',f'b{d}.npy'));ST=np.vstack([np.c_[np.loadtxt(HERE+'/states3d.txt'),np.full(1679,1e300)],np.loadtxt(HERE+'/dimer_states.txt')[:,:4]]);SM=int(os.environ.get('SAMPLE','1'));NOD=False;QC=Fr(1,3) if d==3 else Fr(0);NQ=3 if d==3 else 2;CM=-1/3-1e-9 if d==3 else -1.
C1,C2,W1,W2,R1,R2,Ca,Cb,Wa,Wb,ra,rb,CWa,CWb,CRa,CRb,VO=B.T;cor=np.isinf(R2);nb=len(B);vol=I(VO*(1-1e-12),VO*(1+1e-12))
def ntt(Ea,Eb,x1,x2): return (I(Ea,Eb)-x1)/(I(x2)-x1)
tC=ntt(Ca,Cb,C1,C2);tW=ntt(Wa,Wb,W1,W2);R2f=np.where(cor,R1*2,R2);tR=ntt(np.where(cor,R1,ra),np.where(cor,R1,rb),R1,R2f)
def cross(Pa,Pb,xa,xb,ya,yb,x1,x2,y1,y2,tx,ty):
    e=((I(Pa,Pb)-I(x1)*I(ya,yb))-I(y1)*I(xa,xb)+I(x1)*I(y1))/((I(x2)-x1)*(I(y2)-y1))
    f=tx*ty;g=rt(pos(tx*(1-tx)))*rt(pos(ty*(1-ty)));g=I(-g.b,g.b);h=f+g;return I(np.maximum(e.a,h.a),np.minimum(e.b,h.b))
tCW=cross(CWa,CWb,Ca,Cb,Wa,Wb,C1,C2,W1,W2,tC,tW);tCR=cross(np.where(cor,0,CRa),np.where(cor,0,CRb),Ca,Cb,np.where(cor,R1,ra),np.where(cor,R1,rb),C1,C2,R1,R2f,tC,tR);tCR=I(np.where(cor,0,tCR.a),np.where(cor,0,tCR.b))
def mean(f,ty,txy): return f[0][0]+(f[1][0]-f[0][0])*tC+(f[0][1]-f[0][0])*ty+(f[1][1]-f[1][0]-f[0][1]+f[0][0])*txy
VT=np.array([[(i>>j)&1 for j in range(5)] for i in range(32)])
def chord(a,b,x,U,reg):
    t=(x-ST[a,0])/(I(ST[b,0])-ST[a,0]);e=0-T2*(ST[a,1]+(I(ST[b,1])-ST[a,1])*t)+EPS
    return e if reg==1 else e+U*(ST[a,2]+(I(ST[b,2])-ST[a,2])*t)
class V: pass
def phys(P,reg,ro,uu,y,kk,eta):
    v=V();v.rho=I(ro);v.UK=I(kk) if reg else I(uu)*kk;v.k=I(uu)*kk if reg==1 else (I(np.zeros_like(kk)) if reg==2 else I(kk));U=I(uu)
    e=chord(P.a1,P.a2,v.rho,U,reg);v.e=e;v.G=(v.UK-e+y)/T2;v.b=(chord(P.b1,P.b2,v.rho-P.db,U,reg)-e+y)/P.db;v.m=(chord(P.c1,P.c2,v.rho+P.dc,U,reg)-e+y)/P.dc
    th=I(P.th);v.z=1-2*v.rho+3*eta*v.k;v.zt=v.z+th*th*(1-v.z);v.D=v.z+th*(1-v.z)
    v.P2=I(np.zeros_like(ro)) if P.th==0 else (2*th*th*v.rho/I(uu) if reg==1 else 2*th*th*U*v.rho);v.Ur=None if reg==1 and np.min(uu)==0 else (2*v.rho/I(uu) if reg==1 else 2*U*v.rho)
    v.h=[2*v.G,1.5*v.G+.5*(1-v.rho+v.k),1.5*v.G+.5*v.rho][P.hop]
    a=1-2*I(P.rt);v.ze=[1-4*v.rho,1-4*(1-v.rho+v.k)-2*v.k,a*a-4*a*(v.rho-P.rt)-4*(v.G*v.G)-9*v.k,I(-np.ones_like(ro))][P.ze];return v
def value(P,c,mar,note=None):
    (r1,r2),(u1,u2),(y1,y2),(k1,k2),reg=c;L=np.array([[r1,r2],[u1,u2],[y1,y2],[k1,k2],[0.,1.]]);X=[L[j][VT[:,j]][:,None] for j in range(5)]
    v=phys(P,reg,*X);x0=[np.array([[.5*(a+b)]]) for a,b in ((r1,r2),(u1,u2),(y1,y2),(k1,k2))];cc=phys(P,reg,*x0,np.array([[0.]]));mid=lambda i:float(np.squeeze(.5*(i.a+i.b)))
    if np.max(v.e.b)>0: return -9 # y<=2 d rho needs a trial energy <=0
    nf=P.th==1;th=I(P.th);u=1-th;c0,la,n,s=P.c0,P.lam,P.n,P.s;N=I(n)-2*I(s);nu=u*u*n+2*I(s)*th*u;sg=u*s
    z1,z2=np.min(v.zt.a),np.max(v.zt.b);b1=np.min(v.b.a);m1=np.min(v.m.a)
    f1=v.b*z2+b1*(v.zt-z2);f2=v.m*(-z1)+m1*(z1-v.zt);on=f1 if z1>=0 else (f2 if z2<=0 else mx(f1,f2));olo=np.min(f1.a) if z1>=0 else (np.min(f2.a) if z2<=0 else max(np.min(f1.a),np.min(f2.a)))
    base=on+v.P2+T2*(u*u*v.h);blo=float(dn(dn(olo+np.min(v.P2.a))+np.min((T2*(u*u*v.h)).a)))
    Zl=th*th+2*th*u*v.z+u*u*v.ze;Zu=th*th+2*th*u*v.z+u*u
    # upper bound of the double commutator at C; lower bound over the cell of this upper bound (needed for the product b*zt)
    Mof=lambda C: pos(base-T2*(I(C)*(I(np.where(C>=0,Zl.a,Zu.a),np.where(C>=0,Zl.b,Zu.b)))))
    ZlM=float(np.max((Zl+4*(u*u*(v.G*v.G-np.maximum(np.min(v.G.a),0)**2*(1-1e-15)) if P.ze==2 else I(0*X[0]))).b));ZuM=float(np.min(Zu.a))
    Mlow=lambda C: np.maximum(blo-T2*np.where(C>=0,C*ZlM,C*ZuM)-1e-12,0)
    m0=[mid(getattr(cc,a)) for a in ('zt','b','m','P2','h','z','ze','D','rho','G','k')];zt0,bb,mm,p20,h0,z0,ze0,D0,rh0,G0,k0=m0;uu=1-P.th;ur0=mid(cc.Ur) if cc.Ur is not None else 0
    Zl0=P.th**2+2*P.th*uu*z0+uu**2*ze0;Zu0=P.th**2+2*P.th*uu*z0+uu**2;Cm=.5*(Ca+Cb);wm=.5*(Wa+Wb);rm=np.where(cor,1.5*R1,.5*(ra+rb));M0=np.maximum((bb*zt0 if zt0>0 else -mm*zt0)+p20+T2*uu*uu*h0-T2*Cm*np.where(Cm>=0,Zl0,Zu0),1e-3)
    e2=C2-c0;NV=len(VT);tot=I(np.zeros((NV,nb)));done=np.zeros(nb,bool);skipped=0
    if nf: clsA=e2<=-1e-12;done|=clsA
    else:
        q2=I(s)*s+(I(C2)-c0)*N;clsA=q2.b<=0
        # t=0 and B>=-zt
        fA=I(np.zeros((NV,nb)))
        if z2<=0:
            g=[(I(s)*s+(I(C)-c0)*N)/(I(n)-(I(C)-c0)) for C in (np.where(clsA,C1,c0-1),np.where(clsA,C2,c0-1))];g=g[0]+(g[1]-g[0])*tC;fA=(0-v.zt)*g
        # doublon channel
        zz1,zz2=np.min(v.z.a),np.max(v.z.b);okD=np.zeros(nb,bool)
        if not NOD and zz2<-.05 and v.Ur is not None:
            az=-z0;e=Cm-c0;sgm=P.s*uu;nu0=uu*uu*n+2*P.s*P.th*uu;lw=la*wm;bl=T2*h0-T2*Cm*np.where(Cm>=0,ze0,1);ml=np.maximum(mm*az+bl,0);ms=bl*(2+1/az)-T2*Cm*(1+2*az)+ur0;bestF=np.full(nb,1e9);tt=np.zeros(nb)
            rr=np.zeros(nb);pp=np.zeros(nb)
            for ff in np.linspace(0,1,13):
                t=ff*(1+az)/np.maximum(ms,1e-6);R0=az*(nu0-e)-lw*t*t*ml/az;P0=az*(e-sgm-lw*t)-t*lw*(1+az);q0=P0/np.maximum(R0,1e-6);rn=q0*az/(1+az+az*q0*q0)
                for fr in (0,.7,.9,1.,1.15,1.4):
                    r=rn*fr;pi=np.full(nb,1e9)
                    for Cq in (C1,C2):      # e+pi+(g-pi r)^2/(nu-pi r^2-e)=0 is linear in pi; smallest solution over the four corners
                        for wq in (W1,W2):
                            eq=Cq-c0;gg=eq-sgm-la*wq*t;num=-eq*(nu0-eq)-gg*gg;den=(nu0-eq)-eq*r*r-2*gg*r;pi=np.minimum(pi,np.where((num>0)&(den>1e-9),num/np.maximum(den,1e-9),-1))
                    ok_=pi>1e-6;pi=np.where(ok_&(fr>0),pi*(1-1e-6)-1e-7,0.);sp,np_=sgm+pi*r,nu0-pi*r*r;Rq=az*(np_-e)-lw*t*t*ml/az;Pq=az*(e-sp-lw*t)-t*lw*(1+az)
                    with np.errstate(all='ignore'): F=np.maximum(az*(2*sp-np_),az*e-2*t*lw*(1+az)+lw*t*t*ms/az+Pq*Pq/Rq)+pi*r*r*(1+az)
                    F=np.where(ok_&(Rq>2e-3)&(ms>0)&(np_-sp>1e-6),F,1e9);w=F<bestF;bestF=np.where(w,F,bestF);tt=np.where(w,t,tt);rr=np.where(w,r,rr);pp=np.where(w,pi,pp)
            A0=-zt0*(P.s**2+e*(n-2*P.s))/(n-e) if z2<=0 else 0*e
            okD=clsA&(bestF<A0)&(bestF<1e8);t=np.where(okD,tt,0.);pp=np.where(okD,pp,0.);rr=np.where(okD,rr,0.);sgP=sg+I(pp)*rr;nuP=nu-I(pp)*(I(rr)*rr);okD&=(nuP-sgP).a.min(0)>0 if (nuP-sgP).a.ndim>1 else (nuP-sgP).a>0;azv=0-v.z;i1,i2=inv(-zz1),inv(-zz2);mf=v.m*(-zz1)+m1*(zz1-v.z);ph=[[0,0],[0,0]]
            for a,C in enumerate((C1,C2)):
                C=np.where(okD,C,c0-1.);e=I(C)-c0;zc=I(np.where(C>=0,v.ze.a,1.),np.where(C>=0,v.ze.b,1.));b0=T2*v.h-T2*(I(C)*zc);mL=pos(mf+b0);mS=b0+mx(b0*(1+i1),b0*(1+i2))-T2*(I(C)*(1+2*azv))+v.Ur
                for j,w in enumerate((W1,W2)):
                    lw=I(la)*np.where(okD,w,1.);gg=e-sgP-lw*t;ne=nuP-e;okD&=ne.a>0;ne=I(np.maximum(ne.a,1e-6),np.maximum(ne.b,1e-6));okD&=(e+pp+gg*gg/ne).b<=0
                    Rq=azv*ne-lw*t*t*mL*i2;Pq=azv*(e-sgP-lw*t)-t*lw*(1+azv);okD&=Rq.a.min(0)>1e-7;Rq=I(np.maximum(Rq.a,1e-7),np.maximum(Rq.b,1e-7));ph[a][j]=mx(azv*(2*sgP-nuP),azv*e-2*(t*lw*(1+azv))+lw*t*t*mx(mS*i1,mS*i2)+Pq*Pq/Rq)+I(pp)*(I(rr)*rr)*(1+azv)
            fD=mean(ph,tW,tCW)
            tot=I(np.where(okD,fD.a,0.),np.where(okD,fD.b,0.))
        useA=clsA&~okD;tot=I(np.where(useA,fA.a,tot.a),np.where(useA,fA.b,tot.b));done|=clsA
    act=~done;E0=np.maximum(np.where(cor,C2,Cm)-c0,.0);Nd=n-2*P.s
    # amplitude kappa per bin: grid in plain arithmetic at the centre (both rbar ends)
    hi=300*np.maximum(E0,.02) if nf else np.minimum(.97*Nd,300*np.maximum(E0,.02));f=np.linspace(0,1,45)[:,None];be=np.exp(np.log(hi)*(1-f)+np.log(np.minimum(1e-3*np.maximum(E0,.02),hi/2))*f);Mh=np.maximum(np.maximum(Mof(C1).b.max(0),Mof(C2).b.max(0)),M0);ka=np.sqrt(4*la*be/Mh);be=be*M0/Mh
    l=(E0+be) if nf else 2*(n-P.s)-2*np.sqrt(np.maximum((n-np.where(act,E0,0))*(Nd-be),0));F=be*max(zt0,0)+rm/(4*ka)*np.maximum(l-ka*D0/rm,0)**2
    if not nf: F=np.where(be*1.0<Nd*.98,F,1e9)
    ka=np.take_along_axis(ka,F.argmin(0)[None,:],0)[0];ka=np.where(act,ka,1e-3);kk=I(ka)*ka/(4*I(la));ph=[[0,0],[0,0]];LL=I(np.zeros((NV,nb)));QQ=LL;bad=np.zeros(nb,bool)
    b1r=np.maximum((kk*np.maximum(np.minimum(np.minimum(Mlow(C1),Mlow(C2)),np.where((C1<0)&(C2>0),Mlow(0*C1),1e9)),0)).a,0) if z2>0 else 0*C1
    for a,C in enumerate((C1,C2)):
        Ce=np.where(act,C,min(c0,0.));bM=kk*Mof(Ce)
        if nf: l=(I(Ce)-c0)+bM;Q=pos(bM)
        else:
            g=N-bM;bad|=act&(g.a.min(0)<=1e-9);g=I(np.maximum(g.a,1e-9),np.maximum(g.b,1e-9));l=2*(I(n)-s)-2*rt((I(n)-(I(Ce)-c0))*g);Q=pos(bM*z2+b1r*(v.zt-z2)) if z2>0 else I(np.zeros((NV,nb)))
        LL=mx(LL,l);QQ=mx(QQ,Q)
        for j,r in enumerate((R1,R2f)):
            x=pos(l*r-I(ka)*v.D);ph[a][j]=Q+x*x/(4*(I(ka)*r))
    if bad.any(): return -8
    F=mean(ph,tR,tCR)
    Fc=QQ+.25*(LL*LL*np.where(cor,rb,1.)/ka+2*(LL*pos(0-v.D))+I(ka)*(v.D*v.D)/R1)
    F=I(np.where(cor,Fc.a,F.a),np.where(cor,Fc.b,F.b));tot=I(np.where(act,F.a,tot.a),np.where(act,F.b,tot.b));J=ssum(tot*vol);J=I(J.a[:,None],J.b[:,None])
    val=v.G*(1-I(.25*d)*la)-(I(c0)+mar)*v.rho-(0 if nf else 2*(nu*v.k))-J
    if note is not None: note.append((np.min(val.a),okD.sum() if not nf else 0))
    return float(np.min(val.a))
def outside(P,c):
    (r1,r2),(u1,u2),(y1,y2),(k1,k2),reg=c;L=np.array([[r1,r2],[u1,u2],[y1,y2],[k1,k2]]);X=[L[j][VT[:16,j]][:,None] for j in range(4)];v=phys(P,reg,*X,np.zeros((16,1)));g=np.min(v.G.a)
    if g>r2: return True
    if reg==2: return False
    q=I(k2)*u2 if reg==1 else I(k2);return bool(g>(1-I(r1)+3*q+2*rt(2*q*r2)).b)
def parok(P):
    lam,c0,n,s,th=P.lam,P.c0,P.n,P.s,P.th
    if not (0<lam<4/d and 0<=th<=1): return False
    if th==1: return c0<1 and c0>=(-1/3 if d==3 else -1)+1e-9
    e1=1-c0;e3=(-1/3 if d==3 else -1)-c0;u=1-th;return n>e1+1e-9 and n>1e-4 and n-2*s>1e-4 and s*s+e1*(n-2*s)>1e-12 and n-s>1e-4 and s*s+e3*(n-2*s)<-1e-10 and u*u*n+2*s*th*u>=0
def const(P,mar):
    if P.th==1: l0,lq=1-P.c0,max(0,float(QC)+1e-15-P.c0)
    else:
        f=lambda C:(2*(I(P.n)-P.s)-2*rt((I(P.n)-(I(C)-P.c0))*(I(P.n)-2*I(P.s)))).b;l0=float(f(1.));q=float(QC);lq=0. if P.s**2+(q-P.c0)*(P.n-2*P.s)<=-1e-12 else max(0.,float(f(q))+1e-12)
    return mar/(l0+NQ*lq)*(1-1e-9)
def walk(it,P,c,mar,st):
    t=next(it).split()
    if t[0]=='S':
        j=int(t[1]);assert j in (2,3);a,b=c[j];m=.5*(a+b);ok=True
        for h in ((a,m),(m,b)): q=list(c);q[j]=h;ok&=walk(it,P,q,mar,st)
        return ok
    if t[0]=='X': st['X']+=1;ok=st['skip'] or outside(P,c);st['bad']+=not ok;return ok
    P.c0,P.lam,P.n,P.s,P.th=map(float,t[1:6]);P.b1,P.b2,P.c1,P.c2=map(int,t[6:10]);P.db,P.dc,P.rt=map(float,t[10:13]);P.hop,P.ze=map(int,t[13:15])
    if st['skip']: return True
    st['L']+=1;r1,r2=map(Fr,c[0]);db,dc=Fr(P.db),Fr(P.dc);R=lambda i:Fr(ST[i,0]);reg=c[4]
    ok=R(P.b1)<=r1-db and R(P.b2)>=r2-db and R(P.c1)<=r1+dc and R(P.c2)>=r2+dc and P.db>1e-3 and P.dc>1e-3 and parok(P) and all(reg!=1 or ST[i,2]==0 for i in (P.b1,P.b2,P.c1,P.c2)) and all(reg==1 or ST[i,3]>=c[1][1] for i in (P.a1,P.a2,P.b1,P.b2,P.c1,P.c2)) and not (reg==1 and c[1][0]==0 and P.th!=0) and not (reg==2 and P.th!=1)
    w=value(P,c,mar) if ok else -7;st['w'].append((w/(c[0][1]),c[0],c[1],reg,P.th))
    if not w>1e-9: st['bad']+=1;return False
    st['c']=min(st['c'],const(P,mar));return True
if __name__=='__main__':
    mar=float(sys.argv[1])
    for tr in sys.argv[2:]:
        it=iter(open(f'{TR}/{tr}.tree'));st=dict(X=0,L=0,bad=0,w=[],c=9.,skip=False);nr=0;badr=[];BX=[]
        for l in it:
            t=l.split();assert t[0]=='R';reg=int(t[1]);r1,r2,u1,u2=map(float,t[2:6]);P=V();P.a1,P.a2=int(t[6]),int(t[7]);st['skip']=(nr%SM)!=0
            assert reg in (0,1,2) and r1<r2 and 0<=u1<u2 and (reg!=0 or u1>0) and ST[P.a1,0]<=r1 and ST[P.a2,0]>=r2 and (reg!=1 or ST[P.a1,2]==ST[P.a2,2]==0)
            q=float(up(np.float64(T2*r2)));c=[(r1,r2),(u1,u2),(0.,q),(0.,q if reg else float(up(np.float64(q/u1)))),reg];ok=walk(it,P,c,mar,st);nr+=1
            if not st['skip']: BX.append((reg,r1,r2,u1,u2,bool(ok)))
            if not ok: badr.append((reg,r1,r2,u1,u2))
        w=sorted(st['w']);print('TREE',tr,'margin',mar,'roots',len(BX),'leaves',st['L'],'excluded cells',st['X'],'refused leaves',st['bad'],'roots refused',len(badr),'min (value-margin)/rho %.2e'%w[0][0],'median %.2e'%w[len(w)//2][0],'c>=%.6f'%st['c'],flush=True)
        for b in badr[:6]: print('   refused root',b)
        for x in w[:2]: print('   smallest leaf %.2e rho %s u %s reg %d theta %.3f'%x)
        import json;json.dump(BX,open(S+f'accepted_corner_{tr}.json','w'))

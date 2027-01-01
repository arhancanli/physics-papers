# Second evaluation of every explicit number in ball arithmetic: each array carries a radius; every operation adds the propagated radii and the
# rounding error of IEEE double precision (unit 2^-53), radii are rounded up. atan, log, asinh and the Gauss rule come from Arb (python-flint).
# Frequencies >= 0.1: largest distance between the values used by big.py and the lower ball ends. Frequencies <= 0.1: all integrals of Lemma 6 again, then the
# whole bound (two- and one-dimensional sums, polynomials in p, tail) from the ball ends alone, with its own verdict.
import sys,json,time,resource,numpy as np
from flint import arb,ctx
import big,small
from big import NG,BS,LAD,H,H1,EY,CPH,cT,idx
ctx.prec=120; CH=4; U=2.**-53; UP=1+1e-12
class B:
    __array_priority__=100
    def __init__(s,m,r=0.): s.m=np.asarray(m,float); s.r=np.broadcast_to(np.asarray(r,float),s.m.shape)
    def __add__(a,b): b=b if isinstance(b,B) else B(b); m=a.m+b.m; return B(m,(a.r+b.r+U*np.abs(m))*UP)
    __radd__=__add__
    def __neg__(a): return B(-a.m,a.r)
    def __sub__(a,b): return a+(-(b if isinstance(b,B) else B(b)))
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b): b=b if isinstance(b,B) else B(b); m=a.m*b.m; return B(m,(np.abs(a.m)*b.r+a.r*(np.abs(b.m)+b.r)+U*np.abs(m))*UP+1e-290)
    __rmul__=__mul__
    def inv(a): assert (a.m>a.r).all(); m=1/a.m; return B(m,(a.r/(a.m*(a.m-a.r))+U*m)*UP)
    def __truediv__(a,b): return a*(b.inv() if isinstance(b,B) else B(b).inv())
    def __matmul__(a,b): n=a.m.shape[-1]; A=np.abs(a.m); C=np.abs(b.m); return B(a.m@b.m,((A@b.r)+(a.r@(C+b.r))+(n+3)*U*(A@C))*UP+1e-290)
    def __getitem__(a,i): return B(a.m[i],a.r[i])
    @property
    def T(a): return B(a.m.T,a.r.T)
    def sq(a): return a*a
    def sqrt(a): m=np.sqrt(a.m); return B(m,(a.r/np.sqrt(a.m-a.r)+U*m)*UP)
    def clip(a): return B(np.clip(a.m,0,1),a.r)
    def reshape(a,*s): return B(a.m.reshape(*s),a.r.reshape(*s))
    def lo(a): return a.m-a.r*UP-2*U*np.abs(a.m)
    def hi(a): return a.m+a.r*UP+2*U*np.abs(a.m)
def stack(L): return B(np.stack([x.m for x in L]),np.stack([x.r for x in L]))
def cat(L): return B(np.concatenate([x.m for x in L]),np.concatenate([x.r for x in L]))
def frombals(L): return B([float(x.mid()) for x in L],[float(x.rad())*1.0001+2*U*abs(float(x.mid())) for x in L])
_g=[arb.legendre_p_root(NG,k,weight=True) for k in range(NG)][::-1]; XB=frombals([a[0] for a in _g]); WB=frombals([a[1] for a in _g])
def toarb(x): return [arb(float(m),float(r)) for m,r in zip(x.m,x.r)]
def nodes(e):        # exact edges e (doubles) -> nodes and weights as balls
    lo,hi=B(e[:-1]),B(e[1:]); m=(hi+lo)*.5; r=(hi-lo)*.5; n=len(e)-1
    return (m[:,None]+r[:,None]*XB[None,:]).reshape(n*NG),(r[:,None]*WB[None,:]).reshape(n*NG)
def cums(M,ix): A=M[np.ix_(ix,ix)]; n=len(ix); t=np.tril(np.ones((n+1,n)),-1); return B(t)@A@B(t.T)
def cum1(v,ix): n=len(ix); return B(np.tril(np.ones((n+1,n)),-1))@v[np.array(ix)]
def big_ball(W,N,D):
    t=big.Mesh(N,D,W); big.stat(t); d=big.comp(t,W,False); F,ks,ls,ms=big.lower(t,d,range(5),wantm=True)
    br=[0,.5,.65,.8,.9,.97,1.03]
    for n in range(2,N+1): br+=[n-H,n+H]
    P=[];G=[]
    for a,b in zip(br[:-1],br[1:]): L=min(.25 if b<1.1 else .4,1.05*W); k=max(1,int(np.ceil((b-a)/L-1e-9))); x,y=nodes(np.linspace(a,b,k+1)); P.append(x);G.append(y)
    p,g=cat(P),cat(G); W2=B(W)*W; D2=D*D; f=B(1.)/(p*p+D2).sqrt(); hd=[0,H1]+[H]*N
    V=lambda n:((p-float(n)+hd[n])/(2*hd[n])).clip(); R0=1.-V(1); R=[((p-b)/(B(1.)+H1-b)).clip()-V(2) for b in BS]
    for n in range(2,N): x=V(n)-V(n+1); R.append(x*p if n>=4 else x)
    R=stack(R); S=(R*(g*f))@B(np.ones(len(p.m))); E=R/S[:,None]; one=B(np.ones(len(p.m))); pD=B(1.)/((R0*g*f)@one); ker=lambda v:(W2*2.)/(W2+v*v)
    nn=np.flatnonzero(t.nn); Z=E*(g*f); nu=(R0*g*f*pD)[nn]; pn=p[nn]; kk=((nu[None,:]@((ker(pn[:,None]-pn[None,:])*ker(pn[:,None]+pn[None,:]))*.5))@nu[:,None])[0,0]; Pair=B(np.zeros((len(E.m),)*2))
    for i in range(0,len(p.m),250): x=p[i:i+250][:,None]; Pair=Pair+Z[:,i:i+250]@((ker(x-p[None,:])+ker(x+p[None,:]))@Z.T)
    Bu=frombals([2*arb(W)*(x/arb(W)).atan() for x in toarb(p)]); pp=p*p; Bt=(E*(g*Bu/pp))@E.T; cr=E@(g*R0*Bu/pp); Lt=(E*(g/p))@E.T; cL=E@(g*R0/p)
    wg=t.wg; w=cat([B(wg),p[nn]]); Kn=[];HR=[];bo=[]; ns=max(1,int(np.ceil(1.03/min(1.05*W,1.03)-1e-9))); sx,sg=nodes(np.linspace(0,1,ns+1)); yr=XB*H1+1.+H1*0
    for i in range(0,len(w.m),200):
        ww=w[i:i+200][:,None]; a=ker(ww-p[None,:]); b=ker(ww+p[None,:]); Kn.append(((a[:,nn]*b[:,nn])*.5)@nu); HR.append((a+b)@Z.T); s=B(np.zeros(len(ww.m))); xs=ww*sx[None,:]
        for q in range(NG): s=s+((ker(xs+yr[q])+ker(yr[q]-xs))@sg)*(WB[q]*.25)
        bo.append(s)
    Kn,HR,bo=cat(Kn),cat(HR).T,cat(bo); al=[(arb(float(x)).log()-(arb(float(x))/arb(D)).asinh()) for x in wg[1:]]; gi=frombals([b-a for a,b in zip(al[:-1],al[1:])]); ng=t.ng
    be=(B(CPH)@ker(B(np.arange(6.))))/EY; T=stack([B(cT(k,l))@ker(B(np.arange(k+l+1.))) for k,l in zip(ks,ls)]); M2=5.2*1.6/W+2*min(9.7/W**2,t.pD/D*15.6/W); M2b=4/(3*W*W); diff=0.; rad=0.
    for c in range(5):
        ix=idx(c,N); tr=B(np.tril(np.ones((N,N-1)),-1)); Hc=tr@HR[np.array(ix)]; a,b=ks-1,ls-1; q=(a,b); base=(Hc[a]+Hc[b])*.5+Kn[None,:]*2.; crc=cum1(cr,ix); cLc=cum1(cL,ix); res=[]; m=ms[c]
        Btc,Pac,Ltc=cums(Bt,ix)[q],cums(Pair,ix)[q],cums(Lt,ix)[q]
        for x in LAD[c]:
            pq=pD*x; Y=bo[None,:]*pq-base; h=Y.hi()[:,:ng+1]; Ub=np.maximum(h[:,1:],h[:,:-1])+(t.dw**2/8*(M2+pq.m*M2b))*(1+1e-9); e=np.maximum((Ub-m[:,None])*(1+4*U),0); ok=e[:,0]<=0; I=B(e[:,1:])@gi*pq; 
            if x>0: I=B(np.where(ok,I.m,1e9),I.r)
            ba=(Y[:,np.arange(ng+1,len(w.m))]@nu)*B(x); loc=B(ks**2/2.)-Ltc-(1.+cLc[a]+cLc[b])*pq; res.append(T-Btc+Pac*.5-(crc[a]+crc[b])*pq-ba-kk+loc*be-B(m)*(B(1.)-x)-I)
        lo=np.minimum(res[0].lo(),res[1].lo()); diff=max(diff,np.abs(lo-F[c]).max()); rad=max(rad,res[0].r.max(),res[1].r.max())
    return diff,rad
def small_ball(N,D,c,ce):
    s=small.M(N,D,c,ce[0][0]); A0,B0,C0,S0,_,_=s.gram([x[1] for x in ce]); Kl=s.Wl if s.Wl>=.02 else 0.; one=None; Sb=[B(v,1e-14*abs(v)) for v in s.S]; W0s=[x[1] for x in ce]; PB=[]
    for q in s.P:                # the constants S_n are the doubles used by the trial function; only rounding of the coefficients matters
        w,g=nodes(q.e); A=B(q.A,4*U*np.abs(q.A)); E=A[:,:1]/w[None,:]+A[:,1:2]+A[:,2:]*w[None,:]; PB.append((w,g,w/(w*w+D*D).sqrt(),A,E))
    z=lambda:[B(np.zeros((N,N))) for _ in range(N+1)]; AA,BB=z(),z(); CC=[z() for _ in W0s]; SS=[z() for _ in W0s]
    def acc(X,l,nz,v): m=np.zeros((N,N)); r=np.zeros((N,N)); m[np.ix_(nz,nz)]=v.m; r[np.ix_(nz,nz)]=v.r; X[l]=X[l]+B(m,r)
    for j,Q in enumerate(s.P):
        y,gy,cy,Ay,Ey=PB[j]
        for i,P in enumerate(s.P[:j+1]):
            if P.core and Q.core: continue
            nz=np.flatnonzero((np.abs(P.A).sum(1)+np.abs(Q.A).sum(1))>0); l=Q.band; lj,hj=Q.e[:-1],Q.e[1:]; ny=len(y.m)
            for k0 in range(0,len(P.r),CH):
                R=slice(k0*NG,min(len(P.r),k0+CH)*NG); li,hi=P.e[:-1][k0:k0+CH],P.e[1:][k0:k0+CH]; w,gx,cx,Ax,Ex=(PB[i][0][R],PB[i][1][R],PB[i][2][R],PB[i][3],PB[i][4][:,R]); nx=len(w.m); wc=w[:,None]; yc=y[None,:]
                dist=np.maximum(np.maximum(lj-hi[:,None],li[:,None]-hj),0.); v=wc-yc; v2=v*v; gg=(gx[:,None]*gy[None,:])*(.25 if i==j else .5); cc=cx[:,None]*cy[None,:]; wt=gg
                if i==j: iw=B(1.)/(wc*yc); DD=[Ay[n,2]-iw*Ay[n,0] for n in nz]
                else:
                    bad=np.repeat(np.repeat(dist<=1e-13,NG,0),NG,1); sg=1. if P.w[0]>Q.w[0] else -1.; va=v*sg; va=B(np.where(bad,1.,va.m),np.where(bad,0.,va.r)); iv=va.inv()*sg; DD=[(Ex[n][:,None]-Ey[n][None,:])*iv for n in nz]; ms=np.where(bad,0.,1.); wt=wt*ms
                if Kl: wt=wt*(v2/(v2+Kl*Kl))
                DD=stack(DD).reshape(len(nz),nx*ny); w1=wt.reshape(nx*ny); acc(AA,l,nz,(DD*w1)@DD.T); w1=w1*cc.reshape(nx*ny); acc(BB,l,nz,(DD*w1)@DD.T); d2=np.repeat(np.repeat(dist,NG,0),NG,1).ravel()**2; sp=((wc+yc)*(wc+yc)).reshape(nx*ny); sgm=stack([Ex[n][:,None]+Ey[n][None,:] for n in nz]).reshape(len(nz),nx*ny); w2=(gg*cc).reshape(nx*ny)
                for q,W0 in enumerate(W0s): acc(CC[q],l,nz,(DD*(w1*((W0*W0-Kl*Kl)/(d2+W0*W0))))@DD.T); acc(SS[q],l,nz,(sgm*(w2/(sp+W0*W0)))@sgm.T)
    df=0.; rd=0.
    for X,X0 in [(AA,A0),(BB,B0)]+list(zip(CC,C0))+list(zip(SS,S0)):
        t=B(np.zeros((N,N)))
        for l in range(N+1): t=t+X[l]; cu=np.tril(np.ones((N,N)),-1); cu[0]=0; df=max(df,np.abs(t.m-X0[l]).sum()); rd=max(rd,t.r.sum())
    return df,rd,bound_ball(s,c,ce,PB,AA,BB,CC,SS)
def bsum(X): return B(X.m.sum(),(X.r.sum()+(X.m.size+2)*U*np.abs(X.m).sum())*UP)
def up(x): return float(x.upper())*(1+4*U)
def dn(x): v=float(x.lower()); return v-abs(v)*4*U
def core_gain(s,Wl,W0,pg,K):      # lower ends of the three choices of g in Lemma 6 on each cell of p
    D,a,b=s.D,s.a,s.b; at=lambda x:arb(x).atan(); kap=0.
    for z in (.01,.02,.03,.05,.08,.12,.17): R=arb(z)/arb(W0); kap=max(kap,dn((at(R)**2/2+at(R/2)*(at(R*3/2)-at(R)))/(arb(D)**2+arb(z)**2)))
    if W0>=.009:
        x,g=nodes(np.linspace(0,b,int(np.ceil(b/min(.15,1.05*W0)))+1)); g=g/(x*x+D*D).sqrt(); W2=B(W0)*W0; S=B(0.)
        for i in range(0,len(x.m),150): u=x[i:i+150][:,None]; d=u-x[None,:]; e=u+x[None,:]; S=S+((W2/((W2+d*d)*(W2+e*e)))@g)@g[i:i+150]
        kap=max(kap,float((S*(B(Wl)/W0)*(B(Wl)/W0)).lo())-1.0001e-7)
    o=[]
    for p1,p2 in zip(pg[:-1],pg[1:]):
        v=dn(p1*p1*arb(kap)) if kap>0 and p1.lower()>0 else 0.
        if Wl>0:
            for z in (Wl,W0,.5*(Wl+W0),2*W0):
                if z<a:
                    th=1-p2*(arb(s.sh,1e-13)+(arb(a)/arb(z)).log())
                    if th.lower()>0: v=max(v,min(dn(th*th*arb(x)**2/((arb(x)**2+arb(z)**2)*(arb(x)**2+4*arb(z)**2))) for x in (Wl,W0)))
        o.append(v)
    return np.array(o)
def bound_ball(s,c,ce,PB,AA,BB,CC,SS):
    from tail import epsS
    N,D,a,b=s.N,s.D,s.a,s.b; x0,x1=LAD[c]; np_=60 if c==4 else 24; cells=ce; _,_,_,_,err,cor=s.gram([]); err*=1+1e-9; cor*=1+1e-9
    def cu(X):
        o=[X[0]]
        for l in range(1,N+1): o.append(o[-1]+X[l])
        return o
    A,Bm=cu(AA),cu(BB); w=cat([q[0] for q in PB]); g=cat([q[1] for q in PB]); E=B(np.concatenate([q[4].m for q in PB],1),np.concatenate([q[4].r+1e-12*(np.abs(q[3].m)@np.array([2.,1.,11.]))[:,None] for q in PB],1))
    f=B(1.)/(w*w+D*D).sqrt(); gw=g*w; L1=(E*gw)@E.T; c0=(E*gw)@E[0]; o=np.flatnonzero(w.m>b); w2=w*w; a2=B(a)*a; T3=(E[:,o]*(gw[o]*(a2/(w2[o]*(w2[o]-a2)))))@E[:,o].T
    bb=arb(b)*arb(b); rr=(bb/(bb-arb(a)*arb(a))).log()/(2*bb); rem=B(float(rr.mid()),float(rr.rad())*1.01+1e-16); ib2=B(1.)/(B(b)*b); pD=B(s.pD,1e-13); jj=np.arange(1,6.); xg=np.linspace(x0,x1,np_+1); P=pD*xg; P2=P*P; pg=[arb(float(x))*arb(s.pD,1e-13) for x in xg]; dp2=float(((pD*(xg[1:]-xg[:-1])).hi().max())**2/4*(1+1e-9)); out=[]
    exL=1.2992*H/3*(N+.01)*1.001; eps=sum(epsS(N,D))+1e-6
    for q,(Wl,W0) in enumerate(cells):
        W2=B(W0)*W0; Wl2=B(Wl)*Wl; C,S=cu(CC[q]),cu(SS[q]); be=(B(CPH[1:],1e-15)@(B(1.)/(W2+B(jj*jj))))/EY; h0=E[:,o]@(gw[o]*f[o]*(B(1.)/(W2+w2[o]))); gain=core_gain(s,Wl,W0,pg,True); r={}
        for l in range(1,N+1):
            Ml=l+s.hd[l]; u=np.flatnonzero(w.m<Ml); wu=w[u]; sp=wu+Ml; far=B(1.)/(Ml-wu)-B(1.)/sp+W2/(sp*sp*sp*3.); Fa=(E[:,u]*(g[u]*far))@E[:,u].T*.5
            for k in range(1,l+1):
                def quad(X,i,j): return [bsum(X[1:i,1:j]),bsum(X[0,1:i])+bsum(X[0,1:j]),X[0,0]]
                cc=cT(k,l)[1:]; j=np.arange(1,len(cc)+1.); MT=B(np.maximum(cc,0))@(B(1.)/(W2+B(j*j)))+B(np.minimum(cc,0))@(B(1.)/(Wl2+B(j*j)))
                qa=[[x-y for x,y in zip(quad(A[l],n,n),quad(Bm[l],n,n))] for n in (k,l)]; qC=[quad(C[l],k,k),quad(C[l],l,l),quad(C[l],k,l)]; com=[x-y+z+v for x,y,z,v in zip(quad(Bm[l],k,l),quad(S[l],k,l),quad(Fa,k,l),quad(T3,k,l))]; com[2]=com[2]+rem
                lo=[B(k*k/2.)-bsum(L1[1:k,1:l]),B(-1.)-bsum(c0[1:k])-bsum(c0[1:l]),B(0.)]; c1=[-bsum(h0[1:k])-bsum(h0[1:l]),ib2-h0[0]*2.]; best=None
                for th in ((1.,) if k==l else (.5,1.,1.5,2.,3.,5.,9.)):
                    it=B(1.)/th; Dk=[com[i]+((qa[0][i]+qC[0][i])*th+(qa[1][i]+qC[1][i])*it)*.5-qC[2][i] for i in range(3)]; ba=[be*lo[i]-Dk[i] for i in range(3)]; ba[0]=ba[0]+MT-it*(3*err+1.5*cor)-(3*err+1.5*cor)*th; both=None
                    for t0 in (s.sl,s.sh):
                        t=B(t0,1e-13); Q=[ba[0]-c1[0],ba[1]-(c1[1]-t*c1[0]),ba[2]+t*c1[1]]; v=(Q[0]+Q[1]*P+Q[2]*P2).lo(); v=np.minimum(v[1:],v[:-1])-max(float(Q[2].hi()),0.)*dp2; both=v if both is None else np.minimum(both,v)
                    best=both if best is None else np.maximum(best,both)
                r[k,l]=float((best+gain).min())
        k2=min(v for z,v in r.items() if z!=(N,N)); out.append((list((Wl,W0)),r,max(min(r.values())-exL*2/(N*(N+1))*1.0000001,min(k2,r[N,N]-exL*1.0000001))-eps))
    return out
if __name__=='__main__':
    D=float(sys.argv[1]); N=int(sys.argv[2]); t0=time.time(); mode=sys.argv[3]
    if mode=='big':
        part,parts=int(sys.argv[4]),int(sys.argv[5]); rows=json.load(open(sys.argv[6])); Ws=[rows[0][0]]+[r[1] for r in rows]; md=mr=0.
        for W in Ws[part::parts]: d,r=big_ball(W,N,D); sc=2*W*W/(1+W*W); md=max(md,d/sc); mr=max(mr,r/sc); assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<285e6
        print('ball big part %d/%d: %d frequencies, in units 2W^2/(1+W^2): largest |double - lower ball end| %.1e, largest radius %.1e (allowed 3e-5) s %.0f MB %.0f'%(part,parts,len(Ws[part::parts]),md,mr,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)
    else:
        js=json.load(open(sys.argv[5])); tot=9.
        for c in [int(x) for x in sys.argv[4]]:
            md=mr=mv=0.; n=0; fin=9.; end=0.
            for ce in (small.CE4 if c==4 else small.CE):
                d,r,out=small_ball(N,D,c,ce); md=max(md,d); mr=max(mr,r); n+=len(ce); assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<285e6
                for q,F,v in out:
                    assert q[0]==end; end=q[1]; old=next(x[3] for x in js if x[0]==c and x[1]==q); mv=max(mv,max(abs(F[k,l]-z) for k,l,z in old)); fin=min(fin,v)
            assert end==H; tot=min(tot,fin)
            print('ball small b=%.2f: %d frequency cells without gap on (0,%g]; matrices: largest |double - ball midpoint| %.1e, largest radius %.1e; whole bound: largest |small.py - lower ball end| %.1e; smallest FINAL from ball ends %.4f: %s s %.0f MB %.0f'%(BS[c],n,end,md,mr,mv,fin,'PASS' if fin>0 else 'REFUSED',time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)

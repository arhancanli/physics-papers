# Test of the formulas (no proof): random profiles, the form itself by the midpoint rule, no bound used; compared with the lower bounds of big.py and small.py,
# and of the tail lemma with long vectors x.
import sys,json,numpy as np
from big import BS,LAD,H,H1,cT,CPH,EY,Mesh,stat,comp,lower
from small import M,bounds
from tail import epsB,epsS
D=float(sys.argv[1]); N=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); nt=int(sys.argv[4])
def setup(Nc,st):
    e=[np.linspace(0,2e-3,9)[:-1],np.geomspace(2e-3,.02,20)[:-1]]; br=[.02,.5,.65,.8,.9,.97,1.03]
    for n in range(2,Nc+1): br+=[n-H,n+H]
    for a,b in zip(br[:-1],br[1:]): e.append(np.linspace(a,b,max(3,int(np.ceil((b-a)/st)))+1)[:-1])
    e.append(np.geomspace(Nc+H,4e5,700)); e=np.concatenate(e); return (e[1:]+e[:-1])/2,np.diff(e)
def prof(w):
    k=rng.integers(0,5); d=np.full(len(w),D)
    if k==1: d=D*np.where(w<10**rng.uniform(-4,0),1,rng.uniform(0,.3))
    if k==2: d=D*np.where(w<10**rng.uniform(-4,.2),rng.uniform(1e-4,.3),1)
    if k==3: m=rng.integers(2,40); E=np.sort(10**rng.uniform(-3,1.3,m)); d=D*rng.uniform(1e-4,1,m+1)[np.searchsorted(E,w)]
    if k==4: d=D*(.5+.5*np.sin(w*rng.uniform(5,300)))*.999+1e-5
    return np.maximum(d,1e-6)
def cells(w,g,Nc,c,f):
    fD=1/np.sqrt(w*w+D*D); hd=[0,H1]+[H]*Nc; V=lambda n:np.clip((w-n+hd[n])/(2*hd[n]),0,1); R0=1-V(1); b=BS[c]; Q=[np.clip((w-b)/(1+H1-b),0,1)-V(2)]
    for n in range(2,Nc): Q.append((V(n)-V(n+1))*(w if n>=4 else 1))
    Q=np.array(Q); Q/=(Q@(g*fD))[:,None]; p=1/((R0*f)@g); return p,p*((R0*fD)@g),np.vstack([p*R0,Q])      # rows: trial function of cell n (q)
def true_form(W,w,g,f,Q,nc):      # matrix over cells: M_0 and loc part
    c=w*f; G=lambda v:2*W*W/(W*W+v*v); n=(w<nc).sum(); X=Q[:,:n]/w[:n]; mu=(g*c)
    B=np.array([.5*((G(a-w)-G(a+w))@mu) for a in w[:n]]); Z=X*mu[:n]; KZ=np.vstack([(G(w[i:min(n,i+300),None]-w[:n])+G(w[i:min(n,i+300),None]+w[:n]))@Z.T for i in range(0,n,300)]); return (X*(mu[:n]*B))@X.T-.5*Z@KZ,(X*(mu[:n]*w[:n]))@X.T
if __name__=='__main__':
    ca={}; worst=[9.]*3; nb=0; tl=9.
    ks=[(k,l) for k in range(1,N+1) for l in range(k,N+1)]; tri=np.tril(np.ones((N,N)))
    for it in range(nt):
        small=it%2==0; W=float(rng.choice([.014,.0336,.0669,.1]) if small else rng.choice([.1,.15,.3,.8,2,4,9,20,60,300])); w,g=setup(N,min(.02,W/2.2)); f=1/np.sqrt(w*w+prof(w)**2)
        p0,t,_=cells(w,g,N,0,f); c=next(i for i in range(5) if t>=LAD[i][0]-1e-12); p,t,Q=cells(w,g,N,c,f); A,Lc=true_form(W,w,g,f,Q,N+H); sc=2*W*W/(1+W*W)
        be=(CPH@(2*W*W/(W*W+np.arange(6.)**2)))/EY
        if (small,W,c) not in ca:
            if small:
                from small import CE,CE4
                q=next((a,b) for ce in (CE4 if c==4 else CE) for a,b in ce if a<W*.9999<=b); m=M(N,D,c,q[0]); r=bounds(m,[q],*LAD[c],np_=60 if c==4 else 24)[0][0]; ca[small,W,c]=np.array([r[z][0] for z in ks])
            else: m=Mesh(N,D,W); stat(m); F,a,b=lower(m,comp(m,W,False),[c]); ca[small,W,c]=F[0]
        sl=[]
        for i,(k,l) in enumerate(ks):
            T=cT(k,l)@(2*W*W/(W*W+np.arange(k+l+1.)**2)); F=T-A[:k,:l].sum()+be*(k*k/2-Lc[:k,:l].sum()); F/=(2*W*W if small else 1.); lo=ca[small,W,c][i]; u=1. if small else sc; sl.append((F-lo)/u); worst[0]=min(worst[0],F/u)
        worst[1 if small else 2]=min(worst[1 if small else 2],min(sl)); nb+=len(ks)
    print('profiles %d entries %d: smallest true F %.4f; true minus bound: small W %.5f, large W %.5f (must be >= 0)'%(nt,nb,worst[0],worst[1],worst[2]))
    Nl=26; res=[9.,9.]
    for it in range(nt//2):
        W=float(rng.choice([.03,.06,.1,.2,.5,1,2,5,12,30,100])); w,g=setup(Nl,min(.03,W/2.2)); f=1/np.sqrt(w*w+prof(w)**2); p0,t,_=cells(w,g,Nl,0,f); c=next(i for i in range(5) if t>=LAD[i][0]-1e-12); p,t,Q=cells(w,g,Nl,c,f); A,Lc=true_form(W,w,g,f,Q,Nl+H)
        x=1/(np.arange(Nl)+1.); k=rng.integers(0,3); x=np.minimum(x,np.sort(rng.uniform(0,1,Nl))[::-1]**rng.integers(1,4)) if k==1 else (np.where(np.arange(Nl)<rng.integers(N,Nl),np.minimum(x,1/(N+1.)) if 0 else x,0) if k==2 else x); x[0]=1; x=np.minimum.accumulate(x)
        n=np.arange(Nl); L=lambda v:2*W*W/(W*W+v*v); Bn=np.array([.5*sum(L(j) for j in range(-i,i+1)) for i in n]); TM=np.diag(Bn)-.5*(L(n[:,None]-n)+L(n[:,None]+n+1.)); be=(CPH@L(np.arange(6.)))/EY; Fm=TM-A+be*(np.diag(n+.5)-Lc); xh=np.where(n<N,x,0)
        u=2*W*W if W<=.1 else 2*W*W/(1+W*W); d=(x@Fm@x-xh@Fm@xh)/u; q=min(x[N-1]**2,2*x[N-1]*x[N]); ex=be/u*H/3*(N+.01)*1.001+(0 if W<=.1 else H/3*2*W*np.arctan((N+H)/W)*1.001/u); e=sum(epsS(N,D)) if W<=.1 else epsB(W/1.001,W*1.001,N,D); res[0 if W<=.1 else 1]=min(res[0 if W<=.1 else 1],d+ex*q+e)
    print('tail lemma, %d long vectors: F(x)-F(cut x)+allowed loss: small W %.5f, large W %.5f (must be >= 0)'%(nt//2,*res))

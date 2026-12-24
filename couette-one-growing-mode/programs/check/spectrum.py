"""Check program for the count of growing modes (matrix elements: core.py, op.py of this folder; no import from the folders one and two). The matrix S is only a witness: nothing is assumed about it.
usage: spectrum.py pre | tail L0 L1 | fin | strain | res | spec2 FILE CUTOFF inversion shift-reflection"""
import sys,os,json,math,time
import core,op
from op import *
T0=time.time();O=os.path.join(os.environ.get('OUT','.'),'')
RE,KA,ET,DE,TH,M0=250.,.0055,.0055,1.,5250.,-10.646209;CUT=(12,18,38);SC=[.8472,.2743,1.1249,-1.122];SM=1.2189;F0=1.0005
TH=float(os.environ.get('XTH',TH));F0=float(os.environ.get('XF0',F0));os.makedirs(O,exist_ok=True)     # F0: allowed factor for the rank-one term on the tail, asserted at the end
CF=dict(cut=CUT,Lam=390.,kappa=KA+ET,s=[SC[0]+DE/RE+2e-15]+SC[1:],smax=SM+DE/RE+1e-12)
def note(*a): pr(*a,'%.0fs %.0fMB'%(time.time()-T0,mem()))
def loadeig():
    d=np.load(DATA+'modes.npz');o=[{},{}]
    for k in d.files:
        if k=='mu': continue
        ty,l,n=map(int,k.split('_'))
        for i in (0,1):
            for m,v in zip(d[k][0].astype(int),d[k][i+1]):
                if v!=0:
                    assert core.XZ(ty,l,n,int(m)+2-ty),(k,m);o[i][(ty,l,n,int(m)+2-ty)]=float(v)
    return o
def l2(S,ty,js,l,n,ab=False):          # L2 Gram matrix of basis functions, by Gauss quadrature
    F=abs(S.Ff) if ab else S.Ff;return gramT(ty,js,l,n,F,S.wf,np.ones(len(S.wf)))
class Fun:                             # w -> (f,w)_{L2}
    def __init__(Z,S,f):
        Z.g={};d={}
        for (ty,l,n,j),x in f.items(): d.setdefault((ty,l,n,j%2),[]).append((j,x))
        for k,jx in d.items():
            j0=2-k[0];j0+=(k[3]-j0)%2;full=np.arange(j0,S.jt+1,2);v=np.zeros(len(full))
            for j,x in jx: v[(j-j0)//2]=x
            Z.g[k]=(j0,l2(S,k[0],full,k[1],k[2])@v,l2(S,k[0],full,k[1],k[2],True)@abs(v))
    def __call__(Z,k,js,V,ab=False):
        if k not in Z.g: return np.zeros(len(V))
        j0,a,b=Z.g[k];i=(np.asarray(js)-j0)//2;return abs(V)@b[i] if ab else V@a[i]
def setup():
    S=Sys(CF);f,g=loadeig();A,B=Fun(S,f),Fun(S,g);n=S.n;low=[];cls={};c=0
    # B' in the order of the stored S: l, n, type, then index parity class with the smallest index first (type 0: even j first; type 1: odd j first)
    for l in range(S.L1+1):
        for m in range(S.N1+1):
            for ty in (0,1):
                for p in ((0,1) if ty==0 else (1,0)):
                    k=(ty,l,m,p)
                    if k in S.In: q=max(0,len(S.In[k])-(2 if ty==0 else 1));cls[k]=(c,q);low+=list(range(S.ix[k].start,S.ix[k].start+q));c+=q
    low=np.array(low);lm,nm=S.L1+S.Lw,S.N1+S.Nw
    for X in (f,g): assert max(k[1] for k in X)<=lm and max(k[2] for k in X)<=nm and max(k[3] for k in X)+4<=S.jt
    assert (1-KA-ET)*min((al*(lm+1))**2,(ga*(nm+1))**2)*(1-1e-9)>RE*SM+DE+1e-6 and S.jt>=S.jx+S.Jw+7      # modes and indices without coupling: the form is positive there
    ai=np.zeros(n);bi=np.zeros(n);aa=np.zeros(n);ba=np.zeros(n)
    for k,(a,U) in S.U.items(): s=S.ix[k];ai[s]=A(k,a,U);bi[s]=B(k,a,U);aa[s]=A(k,a,U,True);ba[s]=B(k,a,U,True)
    return S,A,B,low,cls,lm,nm,ai,bi,aa,ba
G=gam(ND)
def pre():
    S,A,B,low,cls,lm,nm,ai,bi,aa,ba=setup();n=S.n;q0=len(low);t=np.load(DATA+'multiplier.npz')['upper'];W=np.zeros((q0,q0));W[np.triu_indices(q0)]=t;W=W+np.triu(W,1).T;assert W.shape==(q0,q0) and (W==W.T).all() and np.isfinite(W).all();note('block',n,"B'",q0,'tail l,n <=',lm,nm,'jx jt Q',S.jx,S.jt,S.Q,'eps_G %.1e'%S.eG)
    N={};nN=0.
    for k,(a,U) in S.U.items():
        c,q=cls[k];up=max([abs(U[r,r+1:]).max() for r in range(q)] or [0.]);assert up<1e-13,up
        for r in range(q): U[r,r+1:]=0.                       # exact by the band of the two Gram matrices
        g=gramT(k[0],a,k[1],k[2],S.Ff,S.wf);S.eG=max(S.eG,np.linalg.norm(U@g@U.T-np.eye(len(U)))+G*UP*np.linalg.norm(abs(U)@gramT(k[0],a,k[1],k[2],abs(S.Ff),S.wf)@abs(U).T))
        N[k]=(U@l2(S,k[0],a,k[1],k[2])@U.T,abs(U)@l2(S,k[0],a,k[1],k[2],True)@abs(U).T);nN+=(N[k][1]**2).sum()
    nN=math.sqrt(nN)*UP
    # (C2): T = d(N'+N' S N')d > 0, d = diag(N')^(-1/2)
    T=np.zeros((q0,q0));Ta=np.zeros((q0,q0));d=np.zeros(q0)
    for k,(c,q) in cls.items():
        i=slice(c,c+q);M,Ma=[x[:q,:q] for x in N[k]];d[i]=1/np.sqrt(np.diag(M));T[i]=M@W[i];Ta[i]=Ma@abs(W[i])
    for k,(c,q) in cls.items(): i=slice(c,c+q);M,Ma=[x[:q,:q] for x in N[k]];T[:,i]=T[:,i]@M;Ta[:,i]=Ta[:,i]@Ma;T[i,i]+=M;Ta[i,i]+=Ma
    T*=d[:,None];T*=d;Ta*=d[:,None];Ta*=d;e=G*UP*np.linalg.norm(Ta);del Ta;T=.5*(T+T.T);sh=e+2.1*gam(q0+2)*abs(np.diag(T)).sum();ev=sl.eigvalsh(T,subset_by_index=[0,1]);T[np.arange(q0),np.arange(q0)]-=sh
    try: sl.cholesky(T,lower=True,overwrite_a=True);ok=True
    except sl.LinAlgError: ok=False
    note('RESULT check C2','OK' if ok else 'FAIL','smallest eigenvalues (scaled) %.4g %.4g shift %.1e'%(ev[0],ev[1],sh));del T
    Y=np.zeros((q0,n));dY=0.
    for k,(c,q) in cls.items():
        if q: Y[:,S.ix[k]]=.5*(W[:,c:c+q]@N[k][0][:q]);dY+=((abs(W[:,c:c+q])@N[k][1][:q])**2).sum()
    del W;dY=.5*G*UP*math.sqrt(dY);nY=np.linalg.norm(Y)*UP;np.save(O+'Y.npy',Y);L,K,la,da=S.inblock();I=np.arange(n);asy=abs(K-K.T).max();L[I,I]+=1-2*ET;K[I,I]+=1-KA-ET
    for i in range(n): L[i]+=TH*ai[i]*bi;K[i]+=.5*TH*(ai[i]*bi+bi[i]*ai)
    for k in cls: s=S.ix[k];L[s,s]-=DE*N[k][0];K[s,s]-=DE*N[k][0]
    note('  in-block done, asym %.1e'%asy);x0=TH*np.linalg.norm(aa)*np.linalg.norm(ba)*UP+DE*nN+2*math.sqrt(n);nL=np.linalg.norm(L)*UP;K=K.T;chk()                    # K.T: column order without a copy (asym is in the error bound)
    for a in range(0,n,200): b=slice(a,min(n,a+200));K[:,b]+=2*(Y.T@L[low,b])-4*ET*(Y.T@Y[:,b])
    del L
    for a in range(0,n,200): b=slice(a,min(n,a+200));x=.5*(K[b,a:]+K[a:,b].T);K[b,a:]=x;K[a:,b]=x.T
    err=(2*nY+1)*(S.eG+G*(la+x0))+G*(da+x0)+asy*n+4*ET*nY**2*S.eG+2*dY*nL+8*ET*dY*nY+4*ET*dY**2+gam(n+30)*(2*nY*nL+4*ET*nY**2+np.linalg.norm(K)*UP)
    np.save(O+'K.npy',K);json.dump(dict(err=err,nY=nY,dY=dY,s2=0.,e2=0.,ta=0.,tb=0.,em=0.,N=0,nK=np.linalg.norm(K)*UP,next=0,lm=lm,c2=ok),open(O+'st.json','w'));note('RESULT check in-block part: |Y| %.4g dY %.1e error %.2e'%(nY,dY,err))
def tail(l0,l1):
    st=json.load(open(O+'st.json'));assert st['next']==l0;S,A,B,low,cls,lm,nm,ai,bi,aa,ba=setup();n=S.n;l1=min(l1,lm)
    for k,(a,U) in S.U.items():
        for r in range(cls[k][1]): U[r,r+1:]=0.
    K=np.asfortranarray(np.load(O+'K.npy'));Y=np.load(O+'Y.npy');nY,dY=st['nY'],st['dY'];q_=np.linalg.norm
    for l in range(l0,l1+1):
        for m in range(nm+1):
            for ty in (0,1):
                for p in (0,1):
                    js=np.array([j for j in range(2-ty,S.jt+1) if j%2==p and op.XZ(ty,l,m,j)],int);k=(ty,l,m,p);i0=len(S.In.get(k,()));t=js[i0:]
                    if not len(t): continue
                    V,e=S.tailform(ty,t,l,m);CL,CD,hit=S.rows(ty,l,m,p,t,V,False);La,Da=S.rows(ty,l,m,p,t,V,True)[:2] if hit else (np.zeros_like(CL),np.zeros_like(CD))
                    if i0:
                        a,U=S.U[k];z=len(a);assert (js[:z]==a).all();s=S.ix[k];g=U@gramT(ty,js,l,m,S.Ff,S.wf)[:z,i0:]@V.T;h=U@l2(S,ty,js,l,m)[:z,i0:]@V.T;CL[s]+=(1-2*ET)*g-DE*h;CD[s]+=(1-KA-ET)*g-DE*h
                        g=abs(U)@(abs(gramT(ty,js,l,m,abs(S.Ff),S.wf))+DE*l2(S,ty,js,l,m,True))[:z,i0:]@abs(V).T;La[s]+=g;Da[s]+=g
                    at,bt,xa,xb=A(k,t,V),B(k,t,V),A(k,t,V,True),B(k,t,V,True);CL+=TH*np.outer(ai,bt);CD+=.5*TH*(np.outer(bi,at)+np.outer(ai,bt));M=CD+Y.T@CL[low];nl=q_(La)+TH*q_(aa)*q_(xb);nd=q_(Da)+TH*(q_(ba)*q_(xa)+q_(aa)*q_(xb))
                    st['e2']+=((G*nd+gam(ND+n)*nY*nl)*UP+dY*nl)**2;st['s2']+=float((M*M).sum());st['ta']+=float(q_(at)+G*q_(xa))**2;st['tb']+=float(q_(bt)+G*q_(xb))**2;st['em']=max(st['em'],float(e));st['N']+=len(t);K=dsyrk(-F0,np.asfortranarray(M),1.,K,overwrite_c=1,lower=1);chk()
    np.save(O+'K.npy',K);st['next']=l1+1;st['nK']=max(st['nK'],np.linalg.norm(K)*UP);json.dump(st,open(O+'st.json','w'));note('  tail modes l %d..%d of %d done, tail functions so far %d'%(l0,l1,lm,st['N']))
def fin():
    st=json.load(open(O+'st.json'));assert st['next']==st['lm']+1;K=np.asfortranarray(np.load(O+'K.npy'));n=len(K)
    for a in range(n): K[a,a+1:]=K[a+1:,a]
    lost=st['em']+TH*math.sqrt(st['ta']*st['tb'])*UP*(1+2*st['em']);fac=1/(1-lost)*(1+1e-12);assert fac<=F0;s2,e2=st['s2']*UP,st['e2'];err=st['err']+F0*(2*math.sqrt(s2*e2)+e2+gam(2*st['N']+3000)*(s2+st['nK']))*UP;tr=abs(np.diag(K)).sum();sh=err+2.1*gam(n+2)*tr+gam(10)*np.linalg.norm(K)
    ev=sl.eigvalsh(K,subset_by_index=[0,2],driver='evr');K[np.arange(n),np.arange(n)]-=sh
    try: sl.cholesky(K,lower=True,overwrite_a=True);ok=True
    except sl.LinAlgError: ok=False
    note('RESULT check C1','OK' if ok else 'FAIL','kappa %g eta %g delta %g theta %g block %d tail functions %d |phi_T| %.2e |psi_T| %.2e factor needed %.6f used %.4f smallest eigenvalues before the shift %.4e %.4e %.4e shift %.2e'%(KA,ET,DE,TH,n,st['N'],st['ta']**.5,st['tb']**.5,fac,F0,*ev,sh))
def strain(Mx=300,Mz=450,My=1600):
    """s+D(W_l)>=0. One direction at a time: from the minimum over a line to the next grid point a trigonometric polynomial of degree N with range S rises by at most (S/2)(1-cos(N d))."""
    _,C=load(DATA+'solution.npz');C={k:v for k,v in C.items() if inside(k,CUT)};L,N,J=[max(k[i] for k in C) for i in (1,2,3)];deg=J+2;ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];F=prof(J,ys);y=np.array([float(t.mid()) for t in ys]);lo=9.;hi=0.;q=.5*((1-math.cos(L*math.pi/Mx))+(1-math.cos(N*math.pi/Mz))+(1-math.cos(deg*math.pi/(2*My))));ex=np.exp(2j*np.pi*np.outer(np.arange(Mx),np.arange(-L,L+1))/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),np.arange(-N,N+1))/Mz)
    for c0 in range(0,len(ys),40):
        c=slice(c0,c0+40);V,D=fourier(C,F[:,:,c],False,y[c]);a=(1j*al*np.arange(-L,L+1))[:,None];b=(1j*ga*np.arange(-N,N+1))[None,:]
        for i in range(V.shape[3]):
            g=[[(ex@X@ez.T).real for X in (V[:,:,k,i]*a,D[:,:,k,i],V[:,:,k,i]*b)] for k in range(3)];s=sum(cc*y[c0+i]**(2*m) for m,cc in enumerate(SC));d0,d1,d2=g[0][0],g[1][1],g[2][2];p,r,t=.5*(g[0][1]+g[1][0]),.5*(g[0][2]+g[2][0]),.5*(g[1][2]+g[2][1])
            m=(d0+d1+d2)/3;e0,e1,e2=d0-m,d1-m,d2-m;w=np.sqrt((e0*e0+e1*e1+e2*e2+2*(p*p+r*r+t*t))/6)+1e-300;det=(e0*(e1*e2-t*t)-p*(p*e2-t*r)+r*(p*t-e1*r))/(2*w**3);f=np.arccos(np.clip(det,-1,1))/3;lo=min(lo,float((s+m+2*w*np.cos(f+2*np.pi/3)).min()));hi=max(hi,float((s+m+2*w*np.cos(f)).max()))
        chk()
    S=(hi-lo+2e-6)/(1-2*q);t=np.linspace(0,1,200001);sv=SC[0]+SC[1]*t+SC[2]*t**2+SC[3]*t**3;note('RESULT check strain','OK' if lo-1e-6-q*S>0 else 'FAIL','degrees',L,N,deg,'grid',Mx,Mz,My//2+1,'min %.5f max %.4f loss bound %.5f -> s+D >= %.5f ; sup s %.5f'%(lo,hi,q*S,lo-1e-6-q*S,sv.max()+6e-6*5))
def res():
    import data as dt
    Re,C=load(DATA+'solution.npz');f,g=loadeig();J=max(k[3] for k in C);Jm=2*J+6;Q=(2*(J+2)+Jm+2)//2+2;y,w=gauss(Q);Fp=prof(Jm,y);yy=np.array([float(t.mid()) for t in y]);U=fourier(C,Fp,False,yy);ph,ps=fourier(f,Fp),fourier(g,Fp);L=[max(max(k[i] for k in X) for X in (C,f,g)) for i in (1,2,3)];note('loaded, extents',L)
    def l2f(X):
        d={};o={}
        for (ty,l,n,j),x in X.items(): d.setdefault((ty,l,n,j%2),[]).append((j,x))
        for (ty,l,n,p),jx in d.items():
            a=np.array([j for j in range(2-ty,Jm+1) if j%2==p]);v=np.zeros(len(a));a0=int(a[0])
            for j,x in jx: v[(j-a0)//2]=x
            for j,x in zip(a,gramT(ty,a,l,n,Fp,w,np.ones(Q))@v): o[(ty,l,n,int(j))]=M0*x
        return o
    zf,zg=l2f(f),l2f(g);Ga=sum(zf.get(k,0.)*x for k,x in g.items())/M0;r1,o1=dt.full_dual(ph,[(1.,0,U,ph),(1.,0,ph,U)],Re,Q,Fp,yy,w,Jm,sub=zf,L=2*L[0],N=2*L[1]);pp=dt.pairing(o1,g);del o1;note('  residual of phi %.3e, on psi %.2e'%(r1,pp))
    r2,o2=dt.full_dual(ps,[(-1.,0,U,ps),(1.,1,ps,U)],Re,Q,Fp,yy,w,Jm,sub=zg,L=2*L[0],N=2*L[1]);pq=dt.pairing(o2,f);del o2;note('  residual of psi %.3e, on phi %.2e'%(r2,pq));Z=(np.zeros_like(ph[0]),np.zeros_like(ph[1]));fn,_=dt.full_dual(Z,[(1.,1,ps,ph),(-1.,0,ph,ps)],Re,Q,Fp,yy,w,Jm,sub=None,L=2*L[0],N=2*L[1]);nf,ng=[sum(dt.norms(X,Fp,w)[0].values())**.5 for X in (f,g)];del U,ph,ps
    def sup(X):
        l,n,j=[max(k[i] for k in X) for i in (1,2,3)];Mx,Mz,My=16*l,16*n,16*(j+2);ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];FF=prof(j,ys);m=0.
        for c0 in range(0,len(ys),40):
            V,_=fourier(X,FF[:,:,c0:c0+40])
            for i in range(V.shape[3]):
                B=np.zeros((Mx,Mz,3),complex);B[np.ix_(np.arange(-l,l+1)%Mx,np.arange(-n,n+1)%Mz)]=V[...,i];m=max(m,(np.fft.ifft2(B,axes=(0,1)).real**2).sum(2).max()**.5*Mx*Mz)
        return m/(1-2*(1-math.cos(math.pi/16))-(1-math.cos(math.pi/32)))
    sf,sg,sw=sup(f),sup(g),sup({k:x for k,x in C.items() if not inside(k,CUT)});r=5.05e-6;be=1.3767106;c=4/math.pi*RE;p=c*sw+2*RE*be*r;t=2*math.sqrt(KA*ET)-p;Nz=M0+TH*Ga-DE;R1,R2=r1+c*r*sf,r2+c*r*sg;E=TH*(max(abs(pp),abs(pq))+r*fn+R1*R2/t)/Nz
    note('RESULT check data: Gamma %.10f |f| %.4f |phi| %.6f |psi| %.6f sup phi %.4f psi %.4f cut %.3e ; p %.6f t %.6f N %.3f |R| %.3e |R\'| %.3e E %.5f (needed < %.3f) growth %.7f +- %.2e'%(Ga,fn,nf,ng,sf,sg,sw,p,t,Nz,R1,R2,E,-M0,-M0/RE,E/RE))
def spec(f,Lam,si,ss,k=9):
    """floating point: Galerkin spectrum in the class (inversion sign si, shift-reflection sign ss)"""
    Re,C=load(DATA+f)
    def XZc(ty,l,n,j):
        if l+n==0: return (0,0) if ty==1 and ((j%2==0)==(si>0)) else None
        o=(l+n)%2;z=0 if ss>0 else 1
        if ty==0: Z=o^z;X=(1+j%2+Z)%2
        else: Z=(1-o)^z;X=((j+1)%2+Z)%2
        if si<0: X^=1
        return None if (X and l==0) or (Z and n==0) else (X,Z)
    if si>0 and ss>0: assert all(XZc(ty,l,n,j)==core.XZ(ty,l,n,j) for ty in (0,1) for l in range(5) for n in range(5) for j in range(2-ty,9))
    hc=lambda ty,l,n,t,s,r:core.hat(ty,l,n,t,s,r) if l+n else ([(1.+0j,0),None,None] if ss>0 else [None,None,(1.+0j,0)]);op.XZ,op.hat=XZc,hc
    S=Sys(dict(cut=None,Lam=Lam,kappa=.01,s=SC,smax=SM,bare=1),pad=0,W=C);S.Re=Re;n=S.n;L=np.zeros((n,n),order='F')
    for q,(a,U) in S.U.items():
        L[:,S.ix[q]]=S.rows(*q,a,U,False)[0]
    L[np.arange(n),np.arange(n)]+=1
    ch={q:np.linalg.inv(np.linalg.cholesky(U@l2(S,q[0],a,q[1],q[2])@U.T)) for q,(a,U) in S.U.items()}
    for q,X in ch.items(): L[S.ix[q]]=X@L[S.ix[q]]
    for q,X in ch.items(): L[:,S.ix[q]]=L[:,S.ix[q]]@X.T
    w=-sl.eigvals(L,overwrite_a=True,check_finite=False)/Re;w=w[np.argsort(-w.real)][:k];lab='(s1,s2,s3)=(%s,%s,%s)'%tuple('S' if x>0 else 'A' for x in (ss,si*ss,si));note('RESULT spectrum',f,'Re %g class %s cutoff %g n %d :'%(Re,lab,Lam,n),' '.join('%.6f'%z.real+('' if abs(z.imag)<1e-9 else '%+.5fi'%z.imag) for z in w if z.imag>=-1e-9))
def spec2(f,Lam,si,ss,sh=.01,k=8):
    """as spec, larger spaces: single precision matrix, LU at the shift, ARPACK for the eigenvalues nearest to the growth rate sh; relative residuals printed"""
    import scipy.sparse.linalg as sp
    Re,C=load(DATA+f)
    def XZc(ty,l,n,j):
        if l+n==0: return (0,0) if ty==1 and ((j%2==0)==(si>0)) else None
        o=(l+n)%2;z=0 if ss>0 else 1
        if ty==0: Z=o^z;X=(1+j%2+Z)%2
        else: Z=(1-o)^z;X=((j+1)%2+Z)%2
        if si<0: X^=1
        return None if (X and l==0) or (Z and n==0) else (X,Z)
    op.XZ=XZc;op.hat=lambda ty,l,n,t,s,r:core.hat(ty,l,n,t,s,r) if l+n else ([(1.+0j,0),None,None] if ss>0 else [None,None,(1.+0j,0)])
    S=Sys(dict(cut=None,Lam=Lam,kappa=.01,s=SC,smax=SM,bare=1),pad=0,W=C);S.Re=Re;n=S.n;L=np.zeros((n,n),np.float32,order='F');ch={q:np.linalg.inv(np.linalg.cholesky(U@l2(S,q[0],a,q[1],q[2])@U.T)) for q,(a,U) in S.U.items()}
    for q,(a,U) in S.U.items():
        x=S.rows(*q,a,U,False)[0];x[S.ix[q]]+=np.eye(len(U))
        for t,X in ch.items(): x[S.ix[t]]=X@x[S.ix[t]]
        L[:,S.ix[q]]=x@ch[q].T
    chk();S.W=S.grp=None;L[np.arange(n),np.arange(n)]+=np.float32(sh*Re);lu=sl.lu_factor(L,overwrite_a=True,check_finite=False);inverse=sp.LinearOperator((n,n),matvec=lambda v:sl.lu_solve(lu,v.astype(np.float32),check_finite=False).astype(float),dtype=float)
    w=sp.eigs(inverse,k=k,ncv=60,tol=1e-6,return_eigenvectors=False);w=-(1/w-sh*Re)/Re;w=w[np.argsort(-w.real)];lab='(s1,s2,s3)=(%s,%s,%s)'%tuple('S' if x>0 else 'A' for x in (ss,si*ss,si));note('RESULT spectrum2',f,'Re %g class %s cutoff %g n %d :'%(Re,lab,Lam,n),' '.join('%.6f'%z.real+('' if abs(z.imag)<1e-7 else '%+.5fi'%z.imag) for z in w if z.imag>=-1e-7))
if __name__=='__main__':
    m,a=sys.argv[1],sys.argv[2:]
    if m=='pre': pre()
    elif m=='tail': tail(int(a[0]),int(a[1]))
    elif m=='spec2': spec2(a[0],float(a[1]),int(a[2]),int(a[3]))
    elif m=='spec': spec(a[0],float(a[1]),int(a[2]),int(a[3]))
    else: dict(fin=fin,strain=strain,res=res)[m]()

"""(C1),(C2) in one class with several stored pairs: cone.py pre|tail|fin|loc CLASS [l0 l1]. env: OUT working folder with the witness S_CLASS.npy (made by MAKE_CLASS), XTH0=1 control without deflation"""
from base import *
KA=ET=.008;DE=1.;CUT=(14,17,32);SC=[.7054,.05,6.4988,-11.1464,5.2559];SM=1.37;F0=1.0006;G=gam(ND)
CF=dict(cut=CUT,Lam=310.,kappa=KA+ET,s=[SC[0]+DE/RE+2e-15]+SC[1:],smax=SM+DE/RE+1e-12)
mode,c_=sys.argv[1:3];O=os.environ['OUT']+'/check_%s%s_'%(c_,'_T0' if os.environ.get('XTH0') else '');TH=[0. if os.environ.get('XTH0') else t for t in THE[c_]];XZ=setclass(c_)
WIT=os.environ['OUT']+'/S_%s.npy'%c_
class Fun:
    def __init__(Z,S,f):
        Z.g={};d={}
        for (ty,l,n,j),x in f.items(): assert XZ(ty,l,n,j) is not None;d.setdefault((ty,l,n,j%2),[]).append((j,x))
        for k,jx in d.items():
            j0=2-k[0];j0+=(k[3]-j0)%2;full=np.arange(j0,S.jt+1,2);v=np.zeros(len(full))
            for j,x in jx: v[(j-j0)//2]=x
            Z.g[k]=(j0,l2(S,k[0],full,k[1],k[2])@v,l2(S,k[0],full,k[1],k[2],True)@abs(v))
    def __call__(Z,k,js,V,ab=False):
        if k not in Z.g: return np.zeros(len(V))
        j0,a,b=Z.g[k];i=(np.asarray(js)-j0)//2;return abs(V)@b[i] if ab else V@a[i]
def setup():
    S=op2.Sys(CF);nq=len(TH);P=[(field('eig_%s.npz'%c_,2*q),field('eig_%s.npz'%c_,2*q+1)) for q in range(nq)];AB=[(Fun(S,f),Fun(S,g)) for f,g in P];n=S.n;low=[];cls={};c=0
    for l in range(S.L1+1):
        for m in range(S.N1+1):
            for ty in (0,1):
                for p in ((0,1) if ty==0 else (1,0)):
                    k=(ty,l,m,p)
                    if k in S.In: q=max(0,len(S.In[k])-(2 if ty==0 else 1));cls[k]=(c,q);low+=list(range(S.ix[k].start,S.ix[k].start+q));c+=q
    low=np.array(low);lm,nm=S.L1+S.Lw,S.N1+S.Nw
    for X in [x for q in P for x in q]: assert max(k[1] for k in X)<=lm and max(k[2] for k in X)<=nm and max(k[3] for k in X)+4<=S.jt
    assert (1-KA-ET)*min((al*(lm+1))**2,(ga*(nm+1))**2)*(1-1e-9)>RE*SM+DE+1e-6 and S.jt>=S.jx+S.Jw+7
    v=np.zeros((4,nq,n))
    for k,(a,U) in S.U.items():
        s=S.ix[k]
        for q,(A,B) in enumerate(AB): v[0,q,s]=A(k,a,U);v[1,q,s]=B(k,a,U);v[2,q,s]=A(k,a,U,True);v[3,q,s]=B(k,a,U,True)
    for k,(a,U) in S.U.items():
        q=cls[k][1];up=max([abs(U[r,r+1:]).max() for r in range(q)] or [0.]);assert up<1e-13,up
        for r in range(q): U[r,r+1:]=0.                  # exact: band of the two Gram matrices
        g=gramT(k[0],a,k[1],k[2],S.Ff,S.wf);S.eG=max(S.eG,np.linalg.norm(U@g@U.T-np.eye(len(U)))+G*UP*np.linalg.norm(abs(U)@gramT(k[0],a,k[1],k[2],abs(S.Ff),S.wf)@abs(U).T))
    return S,AB,low,cls,lm,nm,v
nr=np.linalg.norm
def pre():
    S,AB,low,cls,lm,nm,(ai,bi,aa,ba)=setup();n=S.n;q0=len(low);W=np.load(WIT).astype(float);assert W.shape==(q0,q0) and (W==W.T).all() and np.isfinite(W).all();note('block',n,"B'",q0,'tail l,n <=',lm,nm,'jx jt Q',S.jx,S.jt,S.Q,'eps_G %.1e'%S.eG,'theta',TH)
    N={};nN=0.
    for k,(a,U) in S.U.items(): N[k]=(U@l2(S,k[0],a,k[1],k[2])@U.T,abs(U)@l2(S,k[0],a,k[1],k[2],True)@abs(U).T);nN+=(N[k][1]**2).sum()
    nN=math.sqrt(nN)*UP;T=np.zeros((q0,q0));Ta=np.zeros((q0,q0));d=np.zeros(q0)
    for k,(c,q) in cls.items(): i=slice(c,c+q);M,Ma=[x[:q,:q] for x in N[k]];d[i]=1/np.sqrt(np.diag(M));T[i]=M@W[i];Ta[i]=Ma@abs(W[i])
    for k,(c,q) in cls.items(): i=slice(c,c+q);M,Ma=[x[:q,:q] for x in N[k]];T[:,i]=T[:,i]@M;Ta[:,i]=Ta[:,i]@Ma;T[i,i]+=M;Ta[i,i]+=Ma
    T*=d[:,None];T*=d;Ta*=d[:,None];Ta*=d;e=G*UP*nr(Ta);del Ta;T=.5*(T+T.T);sh=e+2.1*gam(q0+2)*abs(np.diag(T)).sum();ev=sl.eigvalsh(T,subset_by_index=[0,1]);T[np.arange(q0),np.arange(q0)]-=sh
    try: sl.cholesky(T,lower=True,overwrite_a=True);ok=True
    except sl.LinAlgError: ok=False
    note('RESULT check C2',c_,'OK' if ok else 'FAIL','smallest eigenvalues (scaled) %.4g %.4g shift %.1e'%(ev[0],ev[1],sh));del T
    Y=np.zeros((q0,n));dY=0.
    for k,(c,q) in cls.items():
        if q: Y[:,S.ix[k]]=.5*(W[:,c:c+q]@N[k][0][:q]);dY+=((abs(W[:,c:c+q])@N[k][1][:q])**2).sum()
    del W;dY=.5*G*UP*math.sqrt(dY);nY=nr(Y)*UP;np.save(O+'Y.npy',Y);L,K,la,da=S.inblock();I=np.arange(n);asy=abs(K-K.T).max();L[I,I]+=1-2*ET;K[I,I]+=1-KA-ET
    for q,t in enumerate(TH):
        for i in range(n): L[i]+=t*ai[q,i]*bi[q];K[i]+=.5*t*(ai[q,i]*bi[q]+bi[q,i]*ai[q])
    for k in cls: s=S.ix[k];L[s,s]-=DE*N[k][0];K[s,s]-=DE*N[k][0]
    x0=sum(t*nr(aa[q])*nr(ba[q]) for q,t in enumerate(TH))*UP+DE*nN+2*math.sqrt(n);nL=nr(L)*UP;K=K.T;chk()
    for a in range(0,n,200): b=slice(a,min(n,a+200));K[:,b]+=2*(Y.T@L[low,b])-4*ET*(Y.T@Y[:,b])
    del L
    for a in range(0,n,200): b=slice(a,min(n,a+200));x=.5*(K[b,a:]+K[a:,b].T);K[b,a:]=x;K[a:,b]=x.T
    err=(2*nY+1)*(S.eG*math.sqrt(n)+G*(la+x0))+G*(da+x0)+asy*n+4*ET*nY**2*S.eG+2*dY*nL+8*ET*dY*nY+4*ET*dY**2+gam(n+30)*(2*nY*nL+4*ET*nY**2+nr(K)*UP)
    np.save(O+'K.npy',K);json.dump(dict(err=err,nY=nY,dY=dY,s2=0.,e2=0.,ta=[0.]*len(TH),tb=[0.]*len(TH),em=0.,N=0,nK=nr(K)*UP,next=0,lm=lm,c2=ok),open(O+'st.json','w'));note('RESULT check in-block part',c_,': |Y| %.4g dY %.1e asym %.1e error %.2e'%(nY,dY,asy,err))
def tail(l0,l1):
    st=json.load(open(O+'st.json'));assert st['next']==l0;S,AB,low,cls,lm,nm,(ai,bi,aa,ba)=setup();n=S.n;l1=min(l1,lm);K=np.asfortranarray(np.load(O+'K.npy'));Y=np.load(O+'Y.npy');nY,dY=st['nY'],st['dY']
    for l in range(l0,l1+1):
        for m in range(nm+1):
            for ty in (0,1):
                for p in (0,1):
                    js=np.array([j for j in range(2-ty,S.jt+1) if j%2==p and XZ(ty,l,m,j)],int);k=(ty,l,m,p);i0=len(S.In.get(k,()));t=js[i0:]
                    if not len(t): continue
                    V,e=S.tailform(ty,t,l,m);CL,CD,hit=S.rows(ty,l,m,p,t,V,False);La,Da=S.rows(ty,l,m,p,t,V,True)[:2] if hit else (np.zeros_like(CL),np.zeros_like(CD))
                    if i0:
                        a,U=S.U[k];z=len(a);assert (js[:z]==a).all();s=S.ix[k];g=U@gramT(ty,js,l,m,S.Ff,S.wf)[:z,i0:]@V.T;h=U@l2(S,ty,js,l,m)[:z,i0:]@V.T;CL[s]+=(1-2*ET)*g-DE*h;CD[s]+=(1-KA-ET)*g-DE*h
                        g=abs(U)@(abs(gramT(ty,js,l,m,abs(S.Ff),S.wf))+DE*l2(S,ty,js,l,m,True))[:z,i0:]@abs(V).T;La[s]+=g;Da[s]+=g
                    nl=nr(La);nd=nr(Da)
                    for q,(A,B) in enumerate(AB):
                        at,bt,xa,xb=A(k,t,V),B(k,t,V),A(k,t,V,True),B(k,t,V,True);CL+=TH[q]*np.outer(ai[q],bt);CD+=.5*TH[q]*(np.outer(bi[q],at)+np.outer(ai[q],bt));nl+=TH[q]*nr(aa[q])*nr(xb);nd+=TH[q]*(nr(ba[q])*nr(xa)+nr(aa[q])*nr(xb));st['ta'][q]+=float(nr(at)+G*nr(xa))**2;st['tb'][q]+=float(nr(bt)+G*nr(xb))**2
                    M=CD+Y.T@CL[low];st['e2']+=float((G*nd+gam(ND+n)*nY*nl)*UP+dY*nl)**2;st['s2']+=float((M*M).sum());st['em']=max(st['em'],float(e));st['N']+=len(t);K=dsyrk(-F0,np.asfortranarray(M),1.,K,overwrite_c=1,lower=1);chk()
    np.save(O+'K.npy',K);st['next']=l1+1;st['nK']=max(st['nK'],nr(K)*UP);json.dump(st,open(O+'st.json','w'));note('  tail modes l %d..%d of %d done, tail functions so far %d'%(l0,l1,lm,st['N']))
def fin():
    st=json.load(open(O+'st.json'));assert st['next']==st['lm']+1;K=np.asfortranarray(np.load(O+'K.npy'));n=len(K)
    for a in range(n): K[a,a+1:]=K[a+1:,a]
    lost=st['em']+sum(t*math.sqrt(x*y) for t,x,y in zip(TH,st['ta'],st['tb']))*UP*(1+2*st['em']);fac=1/(1-lost)*(1+1e-12);assert 0<=lost<.5 and fac<=F0;s2,e2=st['s2']*UP,st['e2'];err=st['err']+F0*(2*math.sqrt(s2*e2)+e2+gam(2*st['N']+3000)*(s2+st['nK']))*UP;sh=err+2.1*gam(n+2)*abs(np.diag(K)).sum()+gam(10)*nr(K)
    ev=sl.eigvalsh(K,subset_by_index=[0,2],driver='evr');K[np.arange(n),np.arange(n)]-=sh
    try: sl.cholesky(K,lower=True,overwrite_a=True);ok=True
    except sl.LinAlgError: ok=False
    note('RESULT check C1',c_,'OK' if ok else 'FAIL','kappa %g eta %g delta %g theta'%(KA,ET,DE),TH,'block %d tail functions %d factor needed %.6f used %.4f smallest eigenvalues before the shift %.4e %.4e %.4e shift %.2e'%(n,st['N'],fac,F0,*ev,sh))
def loc():
    S=setup()[0];K=np.load(O+'K.npy');n=len(K)
    for a in range(n): K[a,a+1:]=K[a+1:,a]
    w,v=sl.eigh(K,subset_by_index=[0,2]);
    for i in range(3):
        m={}
        for (ty,l,q,p),s in S.ix.items(): m[(ty,l,q,p)]=float((v[s,i]**2).sum())
        note('RESULT loc',c_,'eigenvalue %.6e'%w[i],'weight by (type,l,n,parity):',' '.join('%s %.3f'%(k,x) for k,x in sorted(m.items(),key=lambda t:-t[1])[:4]))
if mode=='pre': pre()
elif mode=='loc': loc()
elif mode=='tail': tail(int(sys.argv[3]),int(sys.argv[4]))
else: fin()

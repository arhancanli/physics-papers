"""Check program, operator step.  op.py prep|check KAPPA C CUTOFF [nodefl|wrongq]  -> H(v)=<L_c v,v>+c sum (L_c v)(z_i)^2 >= kappa|v|^2 on V.
Assembly by ROWS: (Lt)(z)=<t,z>+Re int t.[-(W.grad)z+(grad W).z],  sym. part = (t,z)+Re/2 int t.(grad W+grad W^T)z.
Rounding: second evaluation with absolute values, gamma(ND) with ND=1500 (longest path counted below, asserted)."""
from core import *
import scipy.linalg as sl
from scipy.linalg.blas import dsyrk,dgemm
u0=2.**-53;gam=lambda n:n*u0/(1-n*u0);ND=1500;UP=1+1e-6;LIM=int(os.environ.get('LIM','1000'))
def pr(*a): print(*a,flush=True)
def chk():
    m=mem()
    if m>LIM: pr('STOP memory',m);sys.exit(3)
    return m
def low(ty,j,k2): return k2+j*(j+1.) if ty else max(k2+(j*(j+1.)+k2)/(1+k2/(j*(j-1.))),k2+2.467)
def gramT(ty,js,l,n,F,w,s=None):
    k2=K2(l,n);f=lambda c:(F[c][js]*(w if s is None else w*s))@F[c][js].T
    if s is None: G=(np.eye(len(js))/k2+2*f(1)+k2*f(0)) if ty==0 else np.eye(len(js))+k2*f(3)
    else: G=(f(1)/k2+f(0)) if ty==0 else f(3)
    return G/mult(l,n)
class Sys:
    def __init__(S,cfg,pad=10,W=None,Lam=None):
        S.Re,C=load(DATA+'fold.npz');S.C={k:v for k,v in C.items() if inside(k,cfg['cut'])} if W is None else W;S.cfg=cfg;Lam=Lam or cfg['Lam'];S.Lw,S.Nw,S.Jw=[max(k[i] for k in S.C) for i in (1,2,3)];S.In={}
        for l in range(32):
            for n in range(16):
                for ty in (0,1):
                    for p in (0,1):
                        js=[j for j in range(2-ty,60) if j%2==p and XZ(ty,l,n,j) and low(ty,j,K2(l,n))<Lam]
                        if js: S.In[(ty,l,n,p)]=js
        if cfg.get('In'): S.In=cfg['In']
        S.L1=max(k[1] for k in S.In);S.N1=max(k[2] for k in S.In);assert S.L1<31 and S.N1<15;S.jx=max(max(v) for v in S.In.values())+pad;S.jt=S.jx+S.Jw+8;S.Q=((S.jx+2)+(S.Jw+2)+(S.jt+2)+2)//2+1;S.yn,S.w=gauss(S.Q);S.F=prof(S.jt,S.yn);S.y=np.array([float(t.mid()) for t in S.yn])
        S.jf=S.jt+20;S.Qf=S.jf+2+5;S.yf,S.wf=gauss(S.Qf);S.Ff=prof(S.jf,S.yf);S.sv=np.array([fl(sum(arb(float(c))*t**(2*i) for i,c in enumerate(cfg['s']))) for t in S.yf]);assert (S.sv>0).all()
        assert 17+4*8+S.Q+S.jt+40+30<ND
        S.W={ab:fourier(S.C,S.F,ab,S.y) for ab in (False,True)};S.U={};S.ix={};c=0;S.eG=0.;S.g8=0.
        for k,js in S.In.items():
            ty,l,n,p=k;a=np.array(js) if cfg.get('bare') else np.arange(js[0],S.jx+1,2);G=gramT(ty,a,l,n,S.Ff,S.wf);i=len(js);assert list(a[:i])==js;U=np.hstack([np.eye(i),np.zeros((i,len(a)-i))])
            if len(a)>i: U[:,i:]=-np.linalg.solve(G[i:,i:],G[i:,:i]).T
            U=np.linalg.solve(np.linalg.cholesky(U@G@U.T),U);Ga=gramT(ty,a,l,n,abs(S.Ff),S.wf);S.eG=max(S.eG,np.linalg.norm(U@G@U.T-np.eye(i))+gam(ND)*UP*np.linalg.norm(abs(U)@Ga@abs(U).T));S.U[k]=(a,U);S.ix[k]=slice(c,c+i);c+=i
        S.n=c;S.grp=[]
        for ty in (0,1):       # padded arrays of the block functions: Z[lev][b,i,q]
            ks=[k for k in S.In if k[0]==ty];m=max(len(S.In[k]) for k in ks);I=np.full((len(ks),m),-1);Z={ab:np.zeros((3-ty,len(ks),m,S.Q)) for ab in (False,True)}
            for b,k in enumerate(ks):
                a,U=S.U[k];I[b,:len(U)]=np.arange(S.ix[k].start,S.ix[k].stop)
                for c in range(3-ty): Z[False][c,b,:len(U)]=U@S.F[3*ty+c][a];Z[True][c,b,:len(U)]=abs(U)@abs(S.F[3*ty+c][a])
            S.grp.append((ty,ks,I,Z,np.array([k[1] for k in ks]),np.array([k[2] for k in ks])))
    def rows(S,ty1,l1,n1,p1,js,V,ab):
        """[n x len(V)] matrices <Lt,z>-part and symmetric part (without the Gram part) for t = V*basis functions js"""
        A=np.abs if ab else (lambda z:z);mi=1. if ab else -1.;WV,WD=S.W[ab];tau=hat(ty1,l1,n1,XZ(ty1,l1,n1,int(js[0])),1,1);T=[(abs(V)@abs(S.F[3*ty1+c][js]) if ab else V@S.F[3*ty1+c][js])*S.w*mult(l1,n1)*S.Re for c in range(2-ty1)];OL=np.zeros((S.n,len(V)));OD=np.zeros((S.n,len(V)));hit=False
        for ty,ks,I,Z,l2,n2 in S.grp:
            sel=np.nonzero((abs(l2-l1)<=S.Lw)&(abs(n2-n1)<=S.Nw))[0]
            if not len(sel): continue
            hit=True;l_,n_=l2[sel],n2[sel];g=np.zeros((2,2-ty1,3-ty,len(sel),S.Q))
            for s in (1,-1):
                for r in (1,-1):
                    P,R=l1-s*l_,n1-r*n_;ok=(abs(P)<=S.Lw)&(abs(R)<=S.Nw)&((s==1)|(l_>0))&((r==1)|(n_>0));o=np.nonzero(ok)[0]
                    if not len(o): continue
                    P,R=P[o],R[o];w=WV[P+S.Lw,R+S.Nw];d=WD[P+S.Lw,R+S.Nw];fac=np.zeros((3,len(o)),complex);lev=[1,0,1] if ty==0 else [0,0,0]
                    for b,x in enumerate(o):
                        k=ks[sel[x]]
                        for i,h in enumerate(hat(ty,k[1],k[2],XZ(ty,k[1],k[2],S.In[k][0]),s,r)):
                            if h: fac[i,b]=h[0]
                    fac=A(fac)[:,:,None];G=[A(1j*al*P)[:,None,None]*w,d,A(1j*ga*R)[:,None,None]*w];adv=A(1j*al*s*l_[o])[:,None]*w[:,0]+A(1j*ga*r*n_[o])[:,None]*w[:,2]
                    for i,h in enumerate(tau):
                        if not h: continue
                        cj,lt=A(np.conj(h[0])),h[1]
                        for j in range(3):
                            if ty==1 and j==1: continue
                            q=cj*fac[j];g[0,lt,lev[j],o]+=(q*G[i][:,j]).real;g[1,lt,lev[j],o]+=.5*(q*(G[i][:,j]+G[j][:,i])).real
                        if not (ty==1 and i==1): q=cj*fac[i];g[0,lt,lev[i],o]+=mi*(q*adv).real;g[0,lt,lev[i]+1,o]+=mi*(q*w[:,1]).real
            for O,h in ((OL,g[0]),(OD,g[1])):
                X=0.
                for lt in range(2-ty1):
                    Y=0.
                    for lz in range(3-ty): Y=Y+Z[ab][lz][sel]*h[lt,lz][:,None,:]
                    X=X+np.matmul(Y,T[lt].T)
                J=I[sel];m=J>=0;O[J[m]]=X[m]
        return OL,OD,hit
    def tailform(S,ty,js,l,n):
        """W, eps, with  W Q' W^T = 1 up to eps ; Q' <= Schur complement of the form (1-kap)G-Re int s|v|^2 over all indices beyond"""
        kap=S.cfg['kappa'];z=len(js);a=np.r_[js,js[-1]+2*np.arange(1,9)];assert a[-1]<=S.jf;k2=K2(l,n);f=lambda F,sg:(1-kap)*gramT(ty,a,l,n,F,S.wf)+sg*S.Re*gramT(ty,a,l,n,F,S.wf,S.sv);Q,Qa=f(S.Ff,-1),f(abs(S.Ff),1);g=(1-kap-S.Re*S.cfg['smax']/low(ty,int(a[z]),k2))/mult(l,n)/(k2 if ty==0 else 1.)*(1-1e-9);assert g>0 and abs(Q[:z,z+6:]).max()<1e-9*abs(Q).max()
        q=Q[:z,:z]-Q[:z,z:]@Q[:z,z:].T/g;qa=Qa[:z,:z]+Qa[:z,z:]@Qa[:z,z:].T/g;q=.5*(q+q.T);V=sl.solve_triangular(np.linalg.cholesky(q),np.eye(z),lower=True);e=np.linalg.norm(V@q@V.T-np.eye(z))+gam(ND)*UP*(np.linalg.norm(abs(V)@qa@abs(V).T)+z);assert e<1e-3;return V,e
    def tails(S,ab,lmax,nmax,A,B):
        kap=S.cfg['kappa']
        for l in range(lmax+1):
            for n in range(nmax+1):
                for ty in (0,1):
                    for p in (0,1):
                        js=np.array([j for j in range(2-ty,S.jt+1) if j%2==p and XZ(ty,l,n,j)],int);k=(ty,l,n,p);i0=len(S.In.get(k,()));t=js[i0:]
                        if not len(t): continue
                        V,e=S.tailform(ty,t,l,n);L,D,hit=S.rows(ty,l,n,p,t,V,False);La,Da=S.rows(ty,l,n,p,t,V,True)[:2] if ab and hit else (np.zeros_like(L),np.zeros_like(D))
                        if i0:
                            a,U=S.U[k];G=gramT(ty,js,l,n,S.Ff,S.wf)[:len(a),i0:];g=U@G@V.T;L[S.ix[k]]+=g;D[S.ix[k]]+=(1-kap)*g
                            if ab: g=abs(U)@abs(gramT(ty,js,l,n,abs(S.Ff),S.wf)[:len(a),i0:])@abs(V).T;La[S.ix[k]]+=g;Da[S.ix[k]]+=g
                        a=np.array([A.get((ty,l,n,int(j)),0.) for j in t]);b=np.array([B.get((ty,l,n,int(j)),0.) for j in t]);yield k,e,L,D,La,Da,V@a,V@b,abs(V)@abs(a),abs(V)@abs(b)
    def on(S,A,ab=False):
        v=np.zeros(S.n)
        for (ty,l,n,p),(a,U) in S.U.items(): x=np.array([A.get((ty,l,n,int(j)),0.) for j in a]);v[S.ix[(ty,l,n,p)]]=abs(U)@abs(x) if ab else U@x
        return v
    def inblock(S):
        L=np.zeros((S.n,S.n));D=np.zeros((S.n,S.n));la=da=0.
        for (ty,l,n,p),(a,U) in S.U.items():
            i=S.ix[(ty,l,n,p)];L[:,i],D[:,i],_=S.rows(ty,l,n,p,a,U,False);x,y,_=S.rows(ty,l,n,p,a,U,True);la+=(x*x).sum();da+=(y*y).sum()
        return L,D,la**.5*UP,da**.5*UP
def dual(C,S):          # coefficients of the functional <F,.>_V for a field F given by coefficients
    g={};o={}
    for (ty,l,n,j),x in C.items(): g.setdefault((ty,l,n,j%2),{})[j]=x
    for (ty,l,n,p),d in g.items():
        a=np.arange(2-ty+((p-ty)%2),max(d)+5,2);assert XZ(ty,l,n,int(a[0]));x=np.array([d.get(int(j),0.) for j in a]);y=gramT(ty,a,l,n,S.Ff,S.wf)@x
        for j,v in zip(a,y): o[(ty,l,n,int(j))]=v
    return o
def main(mode,kapx='.05',cx='60',Lamx='372',ctl=''):
    T0=time.time();cfg=dict(cut=tuple(map(int,os.environ.get('CUT','15,23,50').split(','))),Lam=float(Lamx),kappa=float(kapx),c=float(cx),theta=0. if ctl=='nodefl' else 2.,s=[.9244,.9429,-4.2058,10.5561,-6.8495],smax=1.6013);YF=OUT+'/Ycheck_%s_%s_%s%s.npy'%(kapx,cx,Lamx,ctl);S=Sys(cfg);n=S.n;A,B=[dual({k:v for k,v in load(DATA+'fold.npz',key)[1].items() if inside(k,cfg['cut'])},S) for key in ('x','psi' if ctl=='wrongq' else 'q')];th,kap,c=cfg['theta'],cfg['kappa'],cfg['c'];lm,nm=S.L1+S.Lw,S.N1+S.Nw;I=np.arange(n)
    for X in (A,B): lm=max(lm,max(k[1] for k in X));nm=max(nm,max(k[2] for k in X));assert max(k[3] for k in X)<=S.jt
    assert (1-kap)*min((al*(lm+1))**2,(ga*(nm+1))**2)*(1-1e-9)>S.Re*cfg['smax'];ai,bi,aa,ba=S.on(A),S.on(B),S.on(A,True),S.on(B,True);pr(mode,'block',n,'jx',S.jx,'jt',S.jt,'Q',S.Q,'tail l,n <=',lm,nm,'eG %.1e'%S.eG,'%.0fs %.0fMB'%(time.time()-T0,mem()))
    L,D,la,da=S.inblock();asy=abs(D-D.T).max();L[I,I]+=1;L+=th*np.outer(ai,bi);pr('  in-block %.0fs %.0fMB asym %.1e smallest singular values without/with deflation'%(time.time()-T0,chk(),asy),sl.svdvals(L-th*np.outer(ai,bi))[-3:] if mode=='prep' else '-',sl.svdvals(L)[-3:] if mode=='prep' else '-')
    if mode=='prep':
        del D;T1=np.zeros((n,n),order='F');TL=np.zeros((n,n),order='F');N=0
        for k,e,l_,d_,_,_,a,b,_,_ in S.tails(False,lm,nm,A,B): l_=np.asfortranarray(l_+th*np.outer(ai,b));d_=np.asfortranarray(d_+.5*th*(np.outer(bi,a)+np.outer(ai,b)));T1=dgemm(1.,l_,d_,1.,T1,trans_b=1,overwrite_c=1);TL=dsyrk(1.,l_,1.,TL,overwrite_c=1,lower=1);N+=len(b);chk()
        L-=T1;del T1;TL[I,I]+=1/c;TL=sl.cholesky(TL,lower=True,overwrite_a=True);Y=sl.solve_triangular(TL,L,lower=True,overwrite_b=True);Y=sl.solve_triangular(TL,Y,lower=True,trans='T',overwrite_b=True);np.save(YF,Y.astype(np.float32));pr('RESULT prep |Y| %.4g tail functions %d %.0fs %.0fMB'%(np.linalg.norm(Y),N,time.time()-T0,mem()));return
    Y=np.load(YF).astype(float);nY=np.linalg.norm(Y)*UP;nab=np.linalg.norm(aa)*np.linalg.norm(ba)*th*UP;K=.5*(D+D.T);del D;K+=.5*th*(np.outer(ai,bi)+np.outer(bi,ai));K[I,I]+=1-kap;gD=gam(ND);r2=2*math.sqrt(n);nL=np.linalg.norm(L)*UP
    err=(2*nY+1)*(S.eG+gD*(la+nab+r2))+gD*(da+nab+r2)+asy*n;X=Y.T@L;del L;K+=X;K+=X.T;del X;X=Y.T@Y;X/=c;K-=X;del X;err+=gam(n+20)*(2*nY*nL+nY*nY/c+np.linalg.norm(K)*UP);pr('  error of the in-block part %.2e'%err,'%.0fMB'%chk());s2=e2=ta=tb=em=0.;N=0;M2=np.zeros((n,n),order='F')
    for k,e,l_,d_,La,Da,a,b,a1,b1 in S.tails(True,lm,nm,A,B):
        l_+=th*np.outer(ai,b);M=d_+.5*th*(np.outer(bi,a)+np.outer(ai,b));M+=Y.T@l_;q=np.linalg.norm;nl=q(La)+th*q(aa)*q(b1);nd=q(Da)+th*(q(ba)*q(a1)+q(aa)*q(b1));e2+=((gam(ND)*nd+gam(ND+n)*nY*nl)*UP)**2;s2+=(M*M).sum();ta+=(q(a)+gD*q(a1))**2;tb+=(q(b)+gD*q(b1))**2;em=max(em,e);N+=len(b);M2=dsyrk(1.,np.asfortranarray(M),1.,M2,overwrite_c=1,lower=1);chk()
    lost=em+th*math.sqrt(ta*tb)*UP*(1+2*em);fac=1/(1-lost)*(1+1e-12);eS=fac*(2*math.sqrt(s2*e2)+e2+gam(N+3000)*s2)*UP;err+=eS;i=np.tril_indices(n,-1)
    for a in range(n): M2[a,a+1:]=M2[a+1:,a]
    M2*=fac;K-=M2;err+=gam(30)*(np.linalg.norm(K)+np.linalg.norm(M2));del M2,i;K=.5*(K+K.T);tr=abs(np.diag(K)).sum();sh=err+2.1*gam(n+2)*tr;pr('  tail functions %d |a_T| %.3e |b_T| %.3e eps %.1e fac %.6f error of the tail part %.2e  %.0fs %.0fMB'%(N,ta**.5,tb**.5,em,fac,eS,time.time()-T0,mem()));K[I,I]-=sh;ok=True
    ev=sl.eigvalsh(K,subset_by_index=[0,2],driver='evr')
    try: sl.cholesky(K,lower=True,overwrite_a=True)
    except sl.LinAlgError: ok=False
    pr('RESULT check operator %s kappa %g c %g shift %.2e ; lowest eigenvalues after the shift'%('OK' if ok else 'FAIL',kap,c,sh),ev,'%.0fs %.0fMB'%(time.time()-T0,mem()))
OUT=os.environ.get('OUT','.')
if __name__=='__main__':
    os.makedirs(OUT,exist_ok=True);main(*sys.argv[1:])

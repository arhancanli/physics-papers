# Proposition 3.2: the mixed form q(Phi_A,Phi_B) with two copies (perturbation theory and differences) and its response part from one copy at
# up to one particle per site, for the weights of the text.  control: a longitudinal profile, and weights that are not a flow.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from stiffness_differences import Sys, lattice, low
rng=np.random.default_rng(11)
def proj_solve(H,E,psi,b):
    P=lambda f:f-psi*(psi@f); op=sl.LinearOperator(H.shape,matvec=lambda f:P(H@P(f)-E*P(f)),dtype=float)
    x,i=sl.minres(op,P(b),rtol=1e-13,maxiter=20000); return P(x)
def onecopy(L,N,U):
    S,ix,nb=lattice(L,2); V=L*L; s=Sys(V,N); K=sum((s.mat(*s.hop(nb[j][x],x)) for j in (0,1) for x in range(V)),start=sp.csr_matrix((s.D,)*2))
    H=(sp.diags(.5*U*(s.n*(s.n-1)).sum(1).astype(float))-K-K.T).tocsr(); E,psi=low(H); psi=np.abs(psi)
    SS=.5*np.eye(V)
    for x in range(V):
        for y in range(V): i,j,w=s.hop(x,y); SS[x,y]+=(psi[i]*w*psi[j]).sum()
    return S,ix,nb,V,s,H,E,psi,SS
def weights(L,S,ix,SS):
    V=L*L; sig=np.array([min(SS[ix[(j,z)],0] for j in range(L)) for z in range(L)])**2; sig/=L*sig.sum()
    return {'flow':lambda x,y,u:sig[(S[y,1]-S[u,1])%L]/(SS[x,u]*SS[u,y]),'only u=y':lambda x,y,u:(u==y)/(SS[x,u]*SS[u,y]),'constant w=1/V':lambda x,y,u:1/V}
def resp(L,N,U):
    S,ix,nb,V,s,H,E,psi,SS=onecopy(L,N,U); a=rng.normal(size=L)[S[:,1]]; out=[]
    for nm,prof in (('transverse',a),('longitudinal',np.cos(2*np.pi*S[:,0]/L))):
        A=np.zeros((V,V)); 
        for x in range(V): A[nb[0][x],x]=prof[x]; A[x,nb[0][x]]=-prof[x]
        j=np.zeros(s.D)
        for x in range(V):
            for y in range(V):
                if A[x,y]: i,k,w=s.hop(x,y); j+=np.bincount(i,A[x,y]*w*psi[k],s.D)
        chi=proj_solve(H,E,psi,j); r=np.zeros((V,V))
        for z in range(V):
            for w_ in range(V): i,k,w=s.hop(z,w_); r[z,w_]=(chi[i]*w*psi[k]).sum()
        e=r-r.T; W=(prof**2).sum()
        for wn,f in weights(L,S,ix,SS).items():
            d=q=0.
            for x in range(V):
                for y in range(V):
                    if A[x,y]:
                        b0=y if S[x,0]==(S[y,0]+1)%L else x        # lower end of the bond
                        for u in range(V):
                            w=f(x,y,u) if wn!='only u=y' else (u==b0)/(SS[x,u]*SS[u,y])
                            d+=A[x,y]**2*w*2*SS[x,u]*SS[u,y]; q-=2*A[x,y]*w*(SS[x,u]*e[u,y]-SS[u,y]*e[u,x])
            out.append((nm,wn,d/(4*W),q/(4*W)))
    for o in out: print('one copy 3x3 N=%d U=%g %-12s weights %-14s direct/4W %.6f response/4W %+.3e'%(N,U,*o),flush=True)
    return out
def two(L,N,U):
    S,ix,nb,V,s1,H1,E1,p1,SS=onecopy(L,N,U); t=Sys(2*V,2*N); nc,ns=t.n[:,:V],t.n[:,V:]
    D=.25*U*(nc*(nc-1)+ns*(ns-1)+4*nc*ns).sum(1).astype(float); P=sp.csr_matrix((t.D,)*2)
    for x in range(V):
        j=np.nonzero(ns[:,x]>1)[0]; i=np.searchsorted(t.k,t.k[j]-2*t.p[V+x]+2*t.p[x]); Q=t.mat(i,j,.25*U*np.sqrt(ns[j,x]*(ns[j,x]-1.)*(nc[j,x]+1.)*(nc[j,x]+2.))); P=P+Q+Q.T
        for o in (0,V): Q=t.mat(*t.hop(o+nb[1][x],o+x)); P=P+Q+Q.T
    ev=np.nonzero(ns.sum(1)%2==0)[0]; mm=(nc-ns).astype(float); tot=P.copy(); H=[]
    for x in range(V):
        for o in (0,V): h=t.hop(o+nb[0][x],o+x); H.append((o,x,h)); Q=t.mat(*h); tot=tot+Q+Q.T
    K=(sp.diags(D)-tot).tocsr()[ev][:,ev]; E,psi=low(K); psi=np.abs(psi); B0=(sp.diags(D)-P).tocsr()
    a=rng.normal(size=L)[S[:,1]]; a/=np.sqrt((a**2).mean()); W=(a**2).sum()
    good=True
    for wn,f in weights(L,S,ix,SS).items():
        Q=[]
        for o,x,(i,j,v) in H:
            X=nb[0][x]; w=np.array([f(X,x,u) for u in range(V)],float); Mb=mm@w; Q.append((i,j,v,np.full(len(i),a[x]),(1 if o==0 else -1)*a[x]*(Mb[i]+Mb[j])/2))
        i,j,v,A,B=[np.concatenate([q[k] for q in Q]) for k in range(5)]
        sym=lambda x:(lambda M:(M+M.T).tocsr()[ev][:,ev])(t.mat(i,j,v*x)); asy=lambda x:(lambda M:(M-M.T).tocsr()[ev][:,ev])(t.mat(i,j,v*x))
        lA,lB=asy(A)@psi,asy(B)@psi; xA,xB=proj_solve(K,E,psi,lA),proj_solve(K,E,psi,lB)
        dAB=psi@(sym(A*B)@psi); rAB=-2*xA@lB; qA=psi@(sym(A*A)@psi)-2*xA@lA; qB=psi@(sym(B*B)@psi)-2*xB@lB
        def En(e,g): T=t.mat(i,j,v*np.exp(1j*(e*A+g*B))); return low((B0-T-T.getH()).tocsr()[ev][:,ev],psi.astype(complex))[0]
        fd=[]; sc=1/np.abs(B).max()
        for h in (.1,.05,.025): fd.append((En(h,h*sc)+En(-h,-h*sc)-En(h,-h*sc)-En(-h,h*sc))/(4*h*h*sc)/(4*W))
        rich=[(4*fd[1]-fd[0])/3,(4*fd[2]-fd[1])/3]; rich=(16*rich[1]-rich[0])/15
        print('two copies 3x3 N=%d U=%g %-15s E-2E_N %.0e | PT direct/4W %.8f response/4W %+.2e sum %.8f | differences h=.1,.05,.025: %.6f %.6f %.6f -> %.7f | q(A,A)q(B,B)-q(A,B)^2 >=0: %s'%(N,U,wn,E-2*E1,dAB/(4*W),rAB/(4*W),(dAB+rAB)/(4*W),*fd,rich,qA*qB>=(dAB+rAB)**2),flush=True)
        if wn=='flow': good=good and abs((dAB+rAB)/(4*W)-1)<1e-9 and abs(rich-1)<1e-4 and qA*qB>=(dAB+rAB)**2 and abs(E-2*E1)<1e-9
    return good
if __name__=='__main__':
    if 'control' in sys.argv[1:]:
        o=[x for N,U in ((5,20.),(9,20.)) for x in resp(3,N,U)]; w=[abs(x[2]+x[3]-1) for x in o if x[0]=='longitudinal' or x[1]!='flow']
        print('REFUSED' if min(w)>1e-2 else 'CONTROL ACCEPTED','q(Phi_A,Phi_B)/4W differs from 1 by at least %.3f in %d wrong variants'%(min(w),len(w))); sys.exit(1 if min(w)>1e-2 else 0)
    a=[two(3,N,U) for N,U in ((1,5.),(2,1.),(2,8.))]; o=[x for N,U in ((2,8.),(5,20.),(9,3.35),(9,20.)) for x in resp(3,N,U)]
    e=max(abs(x[2]-1)+abs(x[3]) for x in o if x[:2]==('transverse','flow')); ok=all(a) and e<1e-9
    print('RESULT mixed_form',('' if ok else 'FAILED ')+'%d two-copy and 4 one-copy ground states, q(Phi_A,Phi_B)=4W with error below 1e-9'%len(a)); sys.exit(not ok)

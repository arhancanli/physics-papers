# Section 3 with two copies written out in the occupation basis of the folded species P=(a1+a2)/sqrt2, M=(a1-a2)/(i sqrt2):
# K0=D-(hops and pair changes), phases on the transitions, the opposite twist that depends on the occupation, the mixed form
# q(Phi_A,Phi_B)=4W, its response part 0, and the cost.  Tests of Lemma 3.1, Proposition 3.2 and Lemma 3.3.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from box import Box, solve, ground, basis, finish
rng=np.random.default_rng(11)
def two(dims,N,U):
    B1=Box(dims,N); V=B1.V; L=dims[0]; bd=B1.bonds()
    H1=(-sum(B1.hop(x,y)+B1.hop(y,x) for x,y,j in bd)+sp.diags(U*(B1.S.astype(float)*(B1.S-1)).sum(1)/2)).tocsr(); E,p=ground(H1)
    G=np.array([p@(B1.hop(0,r)@p) for r in range(V)]); S=G.copy(); S[0]+=.5
    diff=lambda x,u:B1.id[tuple((B1.xs[x]-B1.xs[u])%np.array(dims))]; q=2*np.pi*B1.xs/np.array(dims); a=np.array([(G*np.cos(B1.xs@k)).sum() for k in q])
    # folded space: modes 0..V-1 = P, V..2V-1 = M
    F=object.__new__(Box); F.dims=(2*V,); F.V=2*V; F.N=2*N; F.S=basis(2*V,2*N); F.D=len(F.S); F.T={}
    F.key=rng.integers(1,2**60,2*V,dtype=np.int64); h=F.S.astype(np.int64)@F.key; F.H0=h; F.o=np.argsort(h); F.h=h[F.o]; assert (F.h[1:]>F.h[:-1]).all()
    nc=F.S[:,:V].astype(float); ns=F.S[:,V:].astype(float); mu=nc-ns                        # chi_u, diagonal
    Dg=U/4*(nc*(nc-1)+ns*(ns-1)+4*nc*ns).sum(1)
    pair=sum(F.hop(x,V+x)@F.hop(x,V+x) for x in range(V)); pair=pair+pair.T                 # P*P* M M + h.c.
    hc=[F.hop(x,y) for x,y,j in bd]; hs=[F.hop(V+x,V+y) for x,y,j in bd]                    # hop y->x
    P=sum(m+m.T for m in hc)+sum(m+m.T for m in hs)+(U/4)*pair; K0=(sp.diags(Dg)-P).tocsr()
    ev=(ns.sum(1)%2==0).astype(float); proj=sp.diags(ev); w=sl.eigsh((proj@K0@proj+sp.diags((1-ev)*1e4)).tocsr(),k=1,which='SA',tol=1e-12,v0=ev)
    e2=w[0][0]; Psi=w[1][:,0]*np.sign(w[1][:,0].sum())
    mn=Psi[ev>0].min()
    # K_xy sum check and random transition phases never lower the infimum
    low=9e9; v0=np.random.default_rng(1).standard_normal(Dg.size).astype(complex)      # fixed start vector: every run gives the same digits
    for _ in range(3):
        co=P.tocoo(); k=co.row<co.col; ph=rng.uniform(-np.pi,np.pi,k.sum())*rng.choice([.1,.4,1]); d=co.data[k]*np.exp(1j*ph); R=sp.coo_matrix((d,(co.row[k],co.col[k])),P.shape)
        low=min(low,sl.eigsh((sp.diags(Dg.astype(complex))-R-R.conj().T).tocsr(),k=1,which='SA',tol=1e-9,v0=v0)[0][0]-2*E)
    prof=rng.normal(size=dims[1:]) if len(dims)>1 else np.array([1.]); av=lambda x:prof[tuple(B1.xs[x][1:])] if len(dims)>1 else 1.
    Ab=np.array([av(y) if j==0 else 0. for x,y,j in bd]); W=(Ab**2).sum()
    # antisymmetric real matrices L (i L is the current): physical twist and opposite twist with phase (B(n)+B(n'))/2
    phys=sum(A*((hc[i]-hc[i].T)+(hs[i]-hs[i].T)) for i,A in enumerate(Ab) if A!=0)
    def opp(weights):
        L_=0; cost=0
        for i,(x,y,j) in enumerate(bd):
            if j!=0: continue
            Bd=Ab[i]*(mu@weights(x,y)); dB=sp.diags(Bd); X=hc[i]-hs[i]; Kb=hc[i]+hs[i]
            Y=(dB@X+X@dB)/2; L_=L_+Y-Y.T
            for s_ in (hc[i],hs[i]): c=(dB@s_+s_@dB)/2; c2=(dB@c+c@dB)/2; cost+=2*(Psi@(c2@Psi))
        direct=2*sum(Ab[i]*(Psi@((sp.diags(Ab[i]*(mu@weights(x,y)))@(hc[i]-hs[i])+(hc[i]-hs[i])@sp.diags(Ab[i]*(mu@weights(x,y))))/2@Psi)) for i,(x,y,j) in enumerate(bd) if j==0)
        return L_,cost,direct
    z=solve(K0,e2,phys@Psi,Psi); Kd=2*sum(Ab[i]**2*(Psi@((hc[i]+hs[i])@Psi)) for i in range(len(bd))); twoUps=Kd-2*(phys@Psi)@z; Ups=twoUps/2
    Z=S.reshape(L,-1); sig=Z.min(0); m=(sig**2).mean(); gam=np.zeros(V)
    trans=lambda r:int(np.ravel_multi_index(tuple(B1.xs[r][1:]),dims[1:])) if len(dims)>1 else 0
    gm=np.array([sig[trans(r)]**2/(V*m) for r in range(V)])
    flow=lambda x,y:np.array([gm[diff(x,u)]/(S[diff(x,u)]*S[diff(y,u)]) for u in range(V)])
    tilt=np.array([1+.8*np.cos(2*np.pi*B1.xs[r][0]/L+.4) for r in range(V)])
    broken=lambda x,y:flow(x,y)*np.array([tilt[diff(x,u)] for u in range(V)])                # not divergence free
    LB,cost,direct=opp(flow); resp=2*(LB@Psi)@z; qBB=cost-2*(LB@Psi)@solve(K0,e2,LB@Psi,Psi)
    LX,cX,dX=opp(broken); respX=2*(LX@Psi)@z
    n0=a[0]/V; kap=(a[1:]**2).sum()/V; rho=N/V; T0=8*rho*(n0**2+(kap+rho)/V); M0=mu.sum(1)/V; m2=(Psi**2*M0**2).sum()
    ok=abs(e2-2*E)<1e-7 and mn>0 and low>-1e-7 and abs(direct-4*W)<1e-6*W and abs(resp)<1e-6*W and qBB>-1e-7 and cost<=W*T0/m**2*(1+1e-9) and (4*W)**2<=twoUps*cost*(1+1e-9) and abs(m2-2*(n0**2+(kap+rho)/V))<1e-8
    print('%s N=%d U=%g dim %d | E2-2E %.1e min comp %.1e random phases %+.4f | direct/4W %.8f response %.1e | q(B,B) %.4f<=cost %.4f<=W T0/m^2 %.4f | (4W)^2/(2Ups cost) %.4f | not a flow: response/W %.3f | %s'%(dims,N,U,F.D,e2-2*E,mn,low,direct/(4*W),resp,qBB,cost,W*T0/m**2,(4*W)**2/(twoUps*cost),respX/W,'OK' if ok else 'VIOLATED'),flush=True)
    return ok,abs(respX/W)
if __name__=='__main__':
    r=[two(*c) for c in [((3,),2,2.),((4,),2,5.),((4,),3,3.),((5,),3,8.),((3,3),1,3.),((3,3),2,.5),((3,3),2,3.35),((3,3),2,40.),((3,4),2,6.),((3,),4,1.)]]
    finish('two_copies',all(x[0] for x in r),'%d of %d cases as proved; weights that are not a flow give a response in %d'%(sum(x[0] for x in r),len(r),sum(x[1]>1e-4 for x in r)))

# Lemma 5.1 (energy of a finite twist against the bound with the momentum distribution of the twisted state) on rings and small tori,
# and the dependence on the flux in the insulator.  control: the bound multiplied by 4.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from box import Box, ground, finish
def Hth(B,U,th):
    L=B.dims[0]; K=sum(-(np.exp(1j*th/L) if j==0 else 1.)*B.hop(x,y) for x,y,j in B.bonds()); return (K+K.conj().T+sp.diags(U*(B.S.astype(float)*(B.S-1)).sum(1)/2)).tocsr()
def low(H,k=1):
    if H.shape[0]<500: w,v=np.linalg.eigh(H.toarray()); return w,v
    v0=np.random.default_rng(1).standard_normal(H.shape[0]).astype(H.dtype)      # fixed, so that every run gives the same digits
    w,v=sl.eigsh(H,k=max(k,2),which='SA',tol=1e-12,ncv=40,v0=v0); o=np.argsort(w); return w[o],v[:,o]
def dist(B,v):
    G=np.array([sum(np.vdot(v,B.hop(x,B.sh(x,r))@v) for x in range(B.V))/B.V for r in B.xs]); q=2*np.pi*B.xs/np.array(B.dims)   # <a_x^* a_{x+r}>
    return np.array([(G*np.exp(-1j*(B.xs@k))).sum() for k in q]).real,q
def part1():
    bad=n=0; mx=0; loose=0
    for dims,N,Us in [((3,),2,(.5,5,50)),((3,),3,(.5,5,50)),((5,),5,(.5,5,20)),((7,),4,(1,10)),((3,3),3,(.5,3,30)),((3,3),5,(.5,3.35,30)),((3,3),6,(1,10)),((4,4),3,(1,20)),((3,3,3),3,(1,9,60))]:
        B=Box(dims,N); V=B.V; L=dims[0]; rho=N/V
        for U in Us:
            E0=low(Hth(B,U,0.))[0][0]
            for th in (.1,.5,1.5,3.0):
                w,v=low(Hth(B,U,th)); DE=w[0]-E0; a,q=dist(B,v[:,0]); t=th/L
                if w[1]-w[0]<1e-7: continue
                c=abs((a*(a+1)*np.sin(q[:,0]-t)).sum())*4/V; m2=2*(a*(a+1)).sum()/V**2; lb=c*c/(16*N*m2)*(1-rho*c/(6*N*m2))
                n+=1; bad+=(lb>DE+1e-9) or DE<-1e-9 or DE>N*t*t+1e-9; mx=max(mx,lb/DE); loose+=4*lb>DE
                if th in (.5,3.0) and U==Us[0] or U==Us[-1] and th==3.0: print('twist',dims,'N=%d U=%g th=%.1f DE %.6f bound %.6f a0/V %.4f'%(N,U,th,DE,lb,a[0]/V),flush=True)
    return n,bad,mx,loose
def part2():
    for U in (20.,40.,80.):
        r=[]
        for L in (3,4,5,6,7):
            B=Box((L,),L); e=[low(Hth(B,U,th))[0][0] for th in (0.,.3,np.pi)]; r.append((e[2]-e[0],2*(e[1]-e[0])/.09))
        print('ring k=1 U=%g: E(pi)-E(0) for L=3..7'%U,['%.2e'%x[0] for x in r],'successive ratios',['%.3f'%(r[i+1][0]/r[i][0]) for i in range(4)],'E"~',['%.1e'%x[1] for x in r],flush=True)
    for U in (40.,80.,160.):
        B=Box((3,3),9); e=[low(Hth(B,U,th))[0][0] for th in (0.,np.pi)]; print('3x3 k=1 U=%g E(pi)-E(0) %.3e'%(U,e[1]-e[0]),flush=True)
if __name__=='__main__':
    control='control' in sys.argv[1:]; n,bad,mx,loose=part1()
    if control: finish('',0,'bound times 4 violated in %d of %d cases'%(loose,n),loose>0)
    part2(); finish('finite_twist',bad==0,'%d cases, violations %d, largest bound/energy %.4f'%(n,bad,mx))

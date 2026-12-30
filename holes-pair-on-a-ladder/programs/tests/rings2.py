"""Exact diagonalisation of short rings, written separately from own.py, hub.py and tjed.cpp (floating point, not part of the proof): sites numbered leg by leg, all up electrons before all down electrons.
The exchange is built from virtual hops: a->b->a gives J (S.S - n n/4), a->b->c with c different from a gives the three-site terms.
usage: python3 rings2.py 6 (or 4, 8): E(1)-E(0), E(2)-E(0) and the binding energy at the points of Table 1; python3 rings2.py hub: Table 2 (about ten minutes, 0.4 GB)"""
import numpy as np, scipy.sparse as sp, sys
from scipy.sparse.linalg import eigsh, LinearOperator
pc=np.array([bin(i).count("1") for i in range(1<<16)],dtype=np.int64)
def bonds(L,tl,tr): return [(l*L+x,l*L+(x+1)%L,tl) for x in range(L) for l in (0,1)]+[(x,L+x,tr) for x in range(L)]
def nbr(L,tl,tr):
    nb={i:[] for i in range(2*L)}
    for a,b,t in bonds(L,tl,tr): nb[a].append((b,t)); nb[b].append((a,t))
    return nb
def sgn(m,a,b): lo,hi=min(a,b),max(a,b); w=((1<<hi)-1)&~((1<<(lo+1))-1); return 1-2*(pc[m&w]&1)
def tj(L,h,tl,tr,Jl,Jr,U=None):
    n=2*L; N=n-h; nu=(N+1)//2; nd=N-nu
    ups=np.array([m for m in range(1<<n) if bin(m).count("1")==nu]); dns=np.array([m for m in range(1<<n) if bin(m).count("1")==nd]); K=[]
    for u in ups:
        d=dns[(dns&u)==0]; K.append((int(u)<<n)|d)
    K=np.concatenate(K); K.sort(); u=K>>n; d=K&((1<<n)-1); R=[];C=[];V=[]; I=np.arange(len(K)); nb=nbr(L,tl,tr)
    def put(k,uu,dd,v): q=(uu<<n)|dd; r=np.searchsorted(K,q); assert (K[r]==q).all(); R.append(r.astype(np.int32));C.append(k.astype(np.int32));V.append(v)
    for a in range(n):
        for b,t in nb[a]:
            J=Jl if abs(a-b)!=L else Jr
            for s in (0,1):
                x,y=(u,d) if s==0 else (d,u); on=((x>>a)&1)==1
                k=I[on&((x>>b)&1==0)&((y>>b)&1==0)]; z=x[k]^(1<<a)^(1<<b); v=-t*sgn(x[k],a,b)
                put(k,*((z,d[k]) if s==0 else (u[k],z)),v.astype(float))
                k=I[on&((y>>b)&1==1)]; z=x[k]^(1<<a)^(1<<b); g1=sgn(x[k],a,b); y0=y[k]     # doublon on b
                for c,tc in nb[b]:
                    if c!=a and U is None: continue
                    w=-J/4 if U is None else -t*tc/U       # (-t)(-tc)(-1/U)
                    e=((z>>c)&1==0)&((y0>>c)&1==0)
                    if not e.any(): continue
                    kk=k[e]; zz=z[e]; yy=y0[e]; g=g1[e]
                    z2=zz^(1<<b)^(1<<c); put(kk,*((z2,yy) if s==0 else (yy,z2)),w*g*sgn(zz,b,c))
                    y2=yy^(1<<b)^(1<<c); put(kk,*((zz,y2) if s==0 else (y2,zz)),w*g*sgn(yy,b,c))
    H=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(len(K),)*2); del R,C,V
    return float(np.linalg.eigvalsh(H.toarray())[0]) if len(K)<300 else float(eigsh(H,k=1,which="SA",tol=1e-10,return_eigenvectors=False)[0])
def hub(L,h,tl,tr,U):
    n=2*L;N=n-h;nu=(N+1)//2;nd=N-nu
    def kin(m):
        S=np.array([x for x in range(1<<n) if bin(x).count("1")==m]); R=[];C=[];V=[]
        for a,b,t in bonds(L,tl,tr):
            for p,q in ((a,b),(b,a)): k=np.nonzero((((S>>p)&1)==1)&(((S>>q)&1)==0))[0]; R.append(np.searchsorted(S,S[k]^(1<<p)^(1<<q)));C.append(k);V.append(-t*sgn(S[k],p,q).astype(float))
        return S,sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(len(S),)*2)
    A,Ta=kin(nu);B,Tb=kin(nd); D=U*pc[A[:,None]&B[None,:]].astype(float); sh=D.shape
    f=lambda v:(lambda m:(Ta@m+(Tb@m.T).T+D*m).ravel())(v.reshape(sh))
    return float(eigsh(LinearOperator((D.size,)*2,matvec=f,dtype=float),k=1,which="SA",tol=1e-9,ncv=14,return_eigenvectors=False)[0])
def three(f): E=[f(h) for h in (0,1,2)]; return E[1]-E[0],E[2]-E[0],2*E[1]-E[0]-E[2]
A=[(1,.3,.6),(1,.35,.7),(1,.4,.8),(1,.45,.9),(1,.5,1.)]; BC=[(1,.5,.5),(1.1,.5,.605),(1.2,.4,.576),(1.2,.5,.72),(1.4,.4,.784),(1.4,.5,.98)]
m=sys.argv[1]; one=slice(None) if len(sys.argv)<3 else slice(int(sys.argv[2]),int(sys.argv[2])+1)   # optional second argument: one row only
if m=="hub":
    for tr,Jl,Jr in BC[one]:
        U=4/Jl; a=three(lambda h:tj(6,h,1,tr,Jl,Jr)); b=three(lambda h:tj(6,h,1,tr,Jl,Jr,U)); c=three(lambda h:hub(6,h,1,tr,U)); print("L 6 t_r",tr,"U",U,"binding t-J %.4f three-site %.4f Hubbard %.4f"%(a[2],b[2],c[2]),flush=True)
else:
    for tr,Jl,Jr in (A+BC)[one]: r=three(lambda h:tj(int(m),h,1,tr,Jl,Jr)); print("L",m,"t_r",tr,"J",Jl,Jr,"E1-E0 %.5f E2-E0 %.5f b %.4f"%r,flush=True)
print("RESULT",m,"DONE")

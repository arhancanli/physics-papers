# Smallest contrast C (found by successive linear programming, so an UPPER value) of an isotropic block-wise resistivity 1<=rho<=C for which given readings vanish.
# usage: design.py CASE MESHFACTOR BLOCKCELLS [TOL]     finite-volume network on vertices; floating point
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys, resource, time
from scipy.optimize import linprog
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: print("STOP memory %.0f"%m); sys.exit(3)
    return m
class Body:
    def __init__(s,N,h,blk):
        s.N=N; s.h=h; nx,ny,nz=N; v=lambda i,j,k:(i*(ny+1)+j)*(nz+1)+k; s.v=v; s.nv=(nx+1)*(ny+1)*(nz+1)
        I,J,K=np.meshgrid(*[np.arange(a) for a in N],indexing='ij'); I,J,K=I.ravel(),J.ravel(),K.ravel(); nc=len(I); c=np.arange(nc)
        rows=[];cc=[];D=[]
        for ax in range(3):
            for a in (0,1):
                for b in (0,1):
                    o=[a,b]; o.insert(ax,0); p=v(I+o[0],J+o[1],K+o[2]); o[ax]=1; q=v(I+o[0],J+o[1],K+o[2]); D.append((p,q)); cc.append(c)
        p=np.concatenate([d[0] for d in D]); q=np.concatenate([d[1] for d in D]); s.p,s.q,s.c=p,q,np.concatenate(cc)   # one conductance h*sigma_c/4 per (cell, edge)
        B=[-(-a//blk) for a in N]; s.b=(I//blk*B[1]+J//blk)*B[2]+K//blk; s.B=B; s.nb=B[0]*B[1]*B[2]
    def glue(s,sets):   # each set of vertices becomes one node (an electrode of finite size, all at one potential)
        m=np.arange(s.nv)
        for a in sets: m[a]=a.min()
        u,inv=np.unique(m,return_inverse=True); s.p=inv[s.p]; s.q=inv[s.q]; s.nv=len(u); s.map=inv
    def solve(s,x,S):
        sig=np.exp(-x)[s.b]; w=s.h/4*sig[s.c]
        A=sp.coo_matrix((np.r_[w,w,-w,-w,[1.]],(np.r_[s.p,s.q,s.p,s.q,[0]],np.r_[s.p,s.q,s.q,s.p,[0]])),shape=(s.nv,s.nv)).tocsc()
        if s.nv<20000: U=sl.splu(A,permc_spec='MMD_AT_PLUS_A',options=dict(SymmetricMode=True),diag_pivot_thresh=0.).solve(S)
        else:
            M=sp.diags(1/A.diagonal()); U=np.stack([sl.cg(A,S[:,i],rtol=1e-11,M=M,maxiter=20000)[0] for i in range(S.shape[1])],1)
        return U,w
    def gj(s,x,S,pairs):
        U,w=s.solve(x,S); G=np.array([S[:,i]@U[:,j] for i,j in pairs]); d=U[s.p]-U[s.q]; bb=s.b[s.c]
        return G,np.stack([np.bincount(bb,w*d[:,i]*d[:,j],s.nb) for i,j in pairs])
def point(b,x):   # unit current at a point (must be a vertex)
    f=np.zeros(b.nv); k=[round(a/b.h) for a in x]; assert all(abs(k[i]*b.h-x[i])<1e-9 for i in range(3)),x; f[b.v(*k)]=1; return f
def face(b,ax,side):
    n=b.N; r=[np.arange(a+1) for a in n]; r[ax]=np.array([side*n[ax]]); I=np.meshgrid(*r,indexing='ij'); w=np.ones_like(I[0],float)
    for a in range(3):
        if a!=ax: w*=np.where((I[a]==0)|(I[a]==n[a]),.5,1)
    f=np.zeros(b.nv); f[b.v(*[i.ravel() for i in I])]=w.ravel()/w.sum(); return f
c=.5
CASES={ # box, sources
 'line4':((3,1,1),[(0.5,c,1),(1.25-.25,c,1),(2,c,1),(2.5,c,1)]),
 'square4':((1,1,1),[(0,0,1),(1,0,1),(1,1,1),(0,1,1)]),
 'platesq4':((1,1,.5),[(0,0,.5),(1,0,.5),(1,1,.5),(0,1,.5)]),
 'top5':((1,1,1),[(0,0,1),(1,0,1),(1,1,1),(0,1,1),(c,c,0)]),
 'face6':((1,1,1),[(0,c,c),(1,c,c),(c,0,c),(c,1,c),(c,c,0),(c,c,1)]),
 'corner8':((1,1,1),[(i,j,k) for i in (0,1) for j in (0,1) for k in (0,1)]),
 'line6':((3,1,1),[(.5*i+.25-.25+.0,c,1) for i in range(1,6)]+[(1.5,c,0)]),
}
def star(n):
    I,J=np.triu_indices(n,1); A=np.zeros((len(I),n)); A[range(len(I)),I]=1; A[range(len(I)),J]=1; u,sv,vt=np.linalg.svd(A.T); return list(zip(I,J)),vt[n:]
def setup(case,mf,blk):
    if case.startswith('ring'):   # ringL: bar 1x1x(L+3), current through the full end faces, voltage electrodes are rings round the whole circumference, one cell wide
        l=float(case[4:]); b=Body((mf,mf,round((l+3)*mf)),1/mf,blk); i,j,k=[a.ravel() for a in np.meshgrid(*[np.arange(a+1) for a in b.N],indexing='ij')]; rim=(i==0)|(i==mf)|(j==0)|(j==mf); id_=b.v(i,j,k)
        k1=round(1.5*mf); k2=round((1.5+l)*mf); e=[id_[(k==0)],id_[k==b.N[2]],id_[rim&((k==k1)|(k==k1-1))],id_[rim&((k==k2)|(k==k2+1))]]; b.glue(e); S=np.zeros((b.nv,4))
        for a in range(4): S[b.map[e[a][0]],a]=1
        return b,S,[(0,2),(1,2),(0,3),(1,3)],np.array([[1.,-1,-1,1]])
    if case.startswith('edge'):   # edgeD: plate 1x1xD, the four vertical edges are electrodes through the whole thickness
        d=float(case[4:]); b=Body((mf,mf,round(d*mf)),1/mf,blk); e=[np.array([b.v(i,j,k) for k in range(b.N[2]+1)]) for i,j in ((0,0),(mf,0),(mf,mf),(0,mf))]; b.glue(e); S=np.zeros((b.nv,4))
        for a in range(4): S[b.map[e[a][0]],a]=1
        pr,Z=star(4); return b,S,pr,Z
    if case.startswith('bar'):  # barL-k: current through the full end faces of a 1x1x(L+3) bar, k=1: voltage points on one side at distance L; k=2: also on the opposite side
        Lk=case[3:].split('-'); l=float(Lk[0]); k=int(Lk[1]); b=Body((mf,mf,round((l+3)*mf)),1/mf,blk)
        S=[face(b,2,0),face(b,2,1),point(b,(0,c,1.5)),point(b,(0,c,1.5+l))]; pr=[(0,2),(1,2),(0,3),(1,3)]; Z=np.array([[1.,-1,-1,1]])
        if k==2: S+=[point(b,(1,c,1.5)),point(b,(1,c,1.5+l))]; pr+=[(0,4),(1,4),(0,5),(1,5)]; Z=np.kron(np.eye(2),Z)
        return b,np.stack(S,1),pr,Z
    Ls,x=CASES[case]; b=Body(tuple(round(a*mf) for a in Ls),1/mf,blk); pr,Z=star(len(x)); return b,np.stack([point(b,p) for p in x],1),pr,Z
def readings(G,pr,case):   # all four-wire readings, for the report
    if case.startswith(('bar','ring')): return None
    n=max(j for _,j in pr)+1; g=np.zeros((n,n))
    for (i,j),v in zip(pr,G): g[i,j]=g[j,i]=v
    from itertools import combinations
    o=[]
    for a,b,c_,d in combinations(range(n),4): o+=[g[a,c_]-g[b,c_]-g[a,d]+g[b,d],g[a,b]-g[c_,b]-g[a,d]+g[c_,d],g[a,b]-g[d,b]-g[a,c_]+g[d,c_]]
    return np.array(o)
def optimise(b,S,pr,Z,x,D=.8,its=60,mu=20.,tol=0.,G0s=1.,wt=1.,newton=8):   # merit: wt*max x + mu*violation
    def ev(x): G,J=b.gj(x,S,pr); return Z@G/G0s,Z@J/G0s
    r,J=ev(x); viol=lambda r:np.maximum(abs(r)-tol,0).sum(); mer=lambda x,r:wt*x.max()+mu*viol(r); m=mer(x,r); k=len(r); n=b.nb; small=0
    for it in range(its):
        cst=np.r_[np.zeros(n),wt,mu*np.ones(2*k),np.zeros(k)]; Aeq=sp.csr_matrix(np.c_[J,np.zeros(k),np.eye(k),-np.eye(k),np.eye(k)]); Aub=sp.hstack([sp.eye(n),-np.ones((n,1)),sp.csr_matrix((n,3*k))])
        bd=[(max(0,a-D),min(a+D,9)) for a in x]+[(0,None)]*(2*k+1)+[(-tol,tol)]*k
        q=linprog(cst,A_ub=Aub,b_ub=np.zeros(n),A_eq=Aeq,b_eq=J@x-r,bounds=bd,method='highs')
        if q.status: D/=2; continue
        y=q.x[:n]; ry,Jy=ev(y)
        if tol==0 and viol(r)<1e-3*k:   # near a zero: bring the step back to the zero set (least change, cells at their limits stay)
            top=y.max()
            for _ in range(3):
                fr=(y>1e-9)&(y<top-1e-9) if _ else np.ones(n,bool); dy=np.zeros(n); dy[fr]=np.linalg.lstsq(Jy[:,fr],-ry,rcond=1e-10)[0]; y=np.clip(y+dy,0,top); ry,Jy=ev(y)
        my=mer(y,ry)
        if my<m-1e-9: gain=m-my; pred=m-q.fun; x,r,J,m=y,ry,Jy,my; D*=1.5 if gain>.6*pred else (.7 if gain<.2*pred else 1.); small=small+1 if gain<2e-3 else 0
        else: D/=2.5
        D=min(D,2.)
        if D<2e-3 or small>3: break
        peak()
    if viol(r)>.05*k: return x,r
    for _ in range(newton if tol==0 else 0):   # Newton, least change, to machine zero
        x=x-np.linalg.lstsq(J,r,rcond=None)[0]; x-=x.min(); r,J=ev(x)
    return x,r
def smooth(b,rng,amp):   # random start: log-resistivity between 0 and amp, with a random wavelength
    o=np.zeros(b.nb); I=np.stack(np.unravel_index(np.arange(b.nb),b.B),1)/max(b.B)
    for _ in range(12): o+=np.cos(rng.normal(size=3)*rng.uniform(3,9)@I.T+rng.uniform(0,6.3))
    return (o-o.min())/(o.max()-o.min())*amp
def run(case,mf,blk,tol=0.,starts=6,x0=None,report=True):
    t=time.time(); b,S,pr,Z=setup(case,mf,blk); G0,_=b.gj(np.zeros(b.nb),S,pr); u=readings(G0,pr,case); s=np.abs(Z@G0).max() if u is None else 1/(2*np.pi); best=None; allC=[]
    for st in range(starts if x0 is None else 1):
        x=x0 if x0 is not None else smooth(b,np.random.default_rng(st),[.01,2.,4.,3.,5.,1.][st%6])
        if x0 is None: x,r=optimise(b,S,pr,Z,x,tol=tol,G0s=s,its=70,mu=50.,wt=.02,newton=0)   # phase 1: find zeros, contrast almost free
        x,r=optimise(b,S,pr,Z,x,tol=tol,G0s=s,D=.5 if x0 is None else .3,its=60 if x0 is None else 14); x=x-x.min(); ok=np.abs(r).max()<=tol*1.05+1e-9; allC.append("%.2f"%np.exp(x.max()) if ok else "-")
        if ok and (best is None or x.max()<best.max()): best=x
    if best is None: print("%-9s mesh %d blocks %d: no zero found in %d starts, %.0f s"%(case,mf,b.nb,starts,time.time()-t),flush=True); return None
    G1,_=b.gj(best,S,pr); w=readings(G1,pr,case); x=best
    a0,a1=(np.abs(Z@G0).max(),np.abs(Z@G1).max()) if u is None else (np.abs(u).max(),np.abs(w).max())
    np.savetxt(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+"/patterns/design_%s_%d_%d_%g.txt"%(case,mf,blk,tol),x,fmt="%.7f")
    print("%-9s mesh %2d blocks %4d readings %2d tol %g | uniform: largest %.4f | C=%7.3f reading now %.1e | part at min %.2f at max %.2f | starts %s | %.0f s %.0f MB"%(case,mf,b.nb,len(Z),tol,a0,np.exp(x.max()),a1,(x<.02).mean(),(x>x.max()-.02).mean()," ".join(allC),time.time()-t,peak()),flush=True); return x
if __name__=="__main__":
    for spec in sys.argv[1:]:   # CASE,MESH,BLOCK[,TOL[,STARTS[,REFINE]]]
        f=spec.split(',')+['','','']; case,mf,blk=f[0],int(f[1]),int(f[2]); tol=float(f[3] or 0); st=int(f[4] or 6); x=run(case,mf,blk,tol,st)
        if x is not None and not tol:   # how much do independent random changes of every block by up to 5 or 10 per cent spoil the zero?
            b,S,pr,Z=setup(case,mf,blk); f0=lambda x:(lambda G:np.abs(Z@G).max() if readings(G,pr,case) is None else np.abs(readings(G,pr,case)).max())(b.gj(x,S,pr)[0]); u=f0(np.zeros(b.nb)); rng=np.random.default_rng(5)
            print("      random changes of every block:"," ".join("+-%d%%: largest reading/uniform value median %.4f, 95%% below %.4f;"%((100*e,)+tuple(np.quantile([f0(x+np.log1p(rng.uniform(-e,e,b.nb)))/u for _ in range(60)],[.5,.95]))) for e in (.05,.1)),flush=True)
        if f[5] and x is not None: run(case,2*mf,2*blk,tol,1,x0=x)   # same blocks, mesh twice as fine

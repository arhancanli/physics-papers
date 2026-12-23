# Exact diagonalisation of slabs N x L (free in direction 1) and of a torus, charge basis, total charge 0; matrix-free, stops itself at 400 MB.
# Depth in the limit H -> 0 against both bounds, the folding lemma, the true minimiser over all fields, the bulk response; control: the insulator breaks the upper bound.
import numpy as np, scipy.sparse.linalg as sla, resource, sys, time
from scipy.optimize import minimize, nnls
rng=np.random.default_rng(11)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>400: print("MEMORY STOP",m); sys.exit(3)
    return m
def lamN(s,N):
    q=1+s/2-np.sqrt(s+s*s/4); return q*(1-q**(N-1))/((1-q)*(1+q**N))
class Sys:
    def __init__(o,N,L,cut,per=False):
        o.N,o.L,ns=N,L,N*L; b=2*cut+1
        c=np.zeros(1,np.int64); s=np.zeros(1,np.int64)
        for i in range(ns):
            c=(c[None,:]*b+np.arange(b)[:,None]).ravel(); s=(s[None,:]+np.arange(-cut,cut+1)[:,None]).ravel(); k=np.abs(s)<=(ns-1-i)*cut; c,s=c[k],s[k]
        c.sort(); o.dim=len(c); w=b**np.arange(ns); o.ch=np.zeros(o.dim)
        dig=lambda x:(c//w[x])%b
        for x in range(ns): o.ch+=(dig(x)-cut)**2.
        site=lambda i,k:(i%N)*L+k%L
        o.bonds=[(site(i,k),site(i,k+1),2,i,k) for i in range(N) for k in range(L)]+[(site(i,k),site(i+1,k),1,i,k) for i in range(N if per else N-1) for k in range(L)]
        o.h=[]
        for x,y,*_ in o.bonds:
            nx,ny=dig(x),dig(y); ok=(nx<b-1)&(ny>0); to=np.searchsorted(c,c[ok]+w[x]-w[y]); fr=np.nonzero(ok)[0]
            o.h.append((to.astype(np.int32),fr.astype(np.int32)))
        mem()
    def H(o,U,J,A=None):
        "matrix-free: every hop is a pair of index lists"
        z=[1.]*len(o.h) if A is None else np.exp(-1j*np.asarray(A)); t=float if A is None else complex; d=U/2*o.ch
        def mv(x):
            x=x.ravel(); y=(d*x).astype(np.result_type(t,x.dtype))
            for (to,fr),w in zip(o.h,z): y[to]-=J/2*w*x[fr]; y[fr]-=J/2*np.conj(w)*x[to]
            return y
        return sla.LinearOperator((o.dim,)*2,matvec=mv,dtype=t)
    def hop(o,j,p,back=False):
        to,fr=o.h[j]; y=np.zeros(o.dim,p.dtype)
        if back: y[fr]=p[to]
        else: y[to]=p[fr]
        return y
    def ground(o,M,v0=None):
        v0=np.ones(o.dim)+rng.normal(size=o.dim) if v0 is None else v0
        e,v=sla.eigsh(M,k=1,which='SA',v0=v0.astype(M.dtype),tol=1e-11); return e[0],v[:,0]
    def Pi(o,U,J):
        "response matrix for profiles a(x1) on direction 2, per unit area L; also g0"
        M=o.H(U,J); e,p=o.ground(M); N=o.N; g=np.zeros(N); Y=[]
        for i in range(N):
            y=np.zeros(o.dim)
            for j,bd in enumerate(o.bonds):
                if bd[2]==2 and bd[3]==i: u=o.hop(j,p); t=o.hop(j,p,True); g[i]+=(p@(u+t))/2/o.L; y+=J/2*(u-t)
            Y.append(y)
        op=sla.LinearOperator((o.dim,)*2,matvec=lambda x:M@x-e*x+p*(p@x)*10,dtype=float); R=[]
        for y in Y:
            x,info=sla.cg(op,y,rtol=1e-10,maxiter=5000); assert info==0; R.append(x)
        S=np.array([[2*Y[i]@R[m]/o.L for m in range(N)] for i in range(N)]); mem()
        return J*np.diag(g)-S,g,S
def depth(P,g2):
    N=len(P); D=np.diff(np.eye(N),axis=0); v=D.T@np.ones(N-1); return g2*(v@np.linalg.solve(P+D.T@D/g2,v))/(2*g2*g2)
print("START",time.ctime()); bad=0
# E1 depth for H -> 0 of quantum slabs, d = 2: lower bound (every U/J), upper bound lam*(g2J n) where n > 0 (stated for N -> infinity; here only a comparison)
lam=lambda x:(np.sqrt(1+4/x)-1)/2; nd=lambda uj:1-2*0.642882*np.sqrt(uj/2); mx=0
for UJ in (.5,1.,4.,12.,40.):
  for N,L,cuts in ((2,3,(2,3)),(3,3,(1,2)),(4,3,(1,)),(2,4,(1,2)),(3,4,(1,))):
    if UJ<1 and N*L!=6: continue
    if UJ<1: cuts=(3,4)
    if UJ>4: cuts=cuts[:1]
    out=[]
    for cut in cuts:
      P,g,S=Sys(N,L,cut).Pi(UJ,1.); out.append([depth(P,.01),depth(P,1.)])
    lo=[lamN(.01,N),lamN(1.,N)]; ok=all(out[-1][i]>=lo[i]-1e-9 for i in (0,1)); bad+=not ok
    up=lam(nd(UJ)) if nd(UJ)>0 else np.inf; bad+=out[-1][1]>up; mx=max(mx,out[-1][1]/up)
    print("E1 U/J=%g slab %dx%d cuts %s depth(g2J=.01) %s depth(g2J=1) %s lower %s upper(g2J=1) %.3f ok=%s | depth/((N-1)/2) at g2J=1: %.3f"%(UJ,N,L,cuts,np.round([o[0] for o in out],4),np.round([o[1] for o in out],4),np.round(lo,4),up,ok,out[-1][1]/((N-1)/2)),flush=True)
    if UJ==40 and N==4: ins=out[-1][1]
print("CONTROL insulator U/J=40, slab 4x3, g2J=1: depth %.4f, upper bound of U/J=0.5 for every N: %.4f, broken: %s"%(ins,lam(nd(.5)),bool(ins>lam(nd(.5)))))
# E2 folding lemma, slab 2x3 against the torus 4x3: linear response matrix and random fields
S2=Sys(2,3,3); T=Sys(4,3,1,per=True); fold=np.array([[1,0],[0,1],[0,1],[1,0]])
for UJ in (4.,8.,16.):
    PS=S2.Pi(UJ,1.)[0]; PT=fold.T@T.Pi(2*UJ,.5)[0]@fold; PC=fold.T@T.Pi(2*UJ,1.)[0]@fold
    e=np.linalg.eigvalsh(PS-PT)[0]; bad+=e<-1e-8
    print("E2 U/J=%g linear: min eig(slab - folded torus) %.4f, ratio of uniform mode %.3f; control (J not halved) min eig %.4f"%(UJ,e,PS.sum()/PT.sum(),np.linalg.eigvalsh(PS-PC)[0]),flush=True)
for UJ in (4.,8.):
    e0=S2.ground(S2.H(UJ,1.))[0]; t0=T.ground(T.H(2*UJ,.5))[0]
    for trial in range(3):
        A=rng.normal(size=len(S2.bonds))*[.4,1.,3.][trial]; d={(b[2],b[3],b[4]):a for b,a in zip(S2.bonds,A)}
        AT=[(d[(2,min(b[3],3-b[3]),b[4])] if b[2]==2 else (d[(1,0,b[4])] if b[3]==0 else (-d[(1,0,b[4])] if b[3]==2 else 0.))) for b in T.bonds]
        DS=S2.ground(S2.H(UJ,1.,A))[0]-e0; DT=T.ground(T.H(2*UJ,.5,AT))[0]-t0; bad+=DS<DT-1e-7
        print("E2 U/J=%g random field: D_slab %.5f D_torus %.5f"%(UJ,DS,DT),flush=True)
mem()
# E3 true quantum minimiser on the slab 2x3 (d=2), all A free: lower bound, bound on sum B^2, P(2H) >= 4P(H)
UJ=1.; s=1.; N,L=2,3; e0,v0=S2.ground(S2.H(UJ,s)); nb=len(S2.bonds)
C=np.zeros((L,nb)); ix={(b[2],b[3],b[4]):j for j,b in enumerate(S2.bonds)}
for k in range(L): C[k,ix[(2,1,k)]]+=1; C[k,ix[(2,0,k)]]-=1; C[k,ix[(1,0,k)]]+=1; C[k,ix[(1,0,(k+1)%L)]]-=1
def G(A,H):
    e,p=S2.ground(S2.H(UJ,s,A),v0); g=np.array([-(s/2)*2*np.real(p.conj()@(-1j*np.exp(-1j*A[j])*S2.hop(j,p))) for j in range(nb)]); B=C@A
    return e-e0+.5*B@B-H*B.sum(), g+C.T@(B-H)
P={}
for H in (.1,.2,.4,.8,1.6,3.2):
    best=None
    for st in range(3):
        x0=rng.normal(size=nb)*[.05,1.,2.5][st]
        r=minimize(G,x0,args=(H,),jac=True,method='L-BFGS-B',options=dict(maxiter=60,ftol=1e-13,gtol=1e-7))
        if best is None or r.fun<best.fun: best=r
    B=C@best.x; P[H]=-best.fun; LAM=P[H]/(L*H*H); la=B.sum()/(2*L*H); lo=lamN(s,N)
    ok=LAM>=lo-1e-7 and B@B<=2*L*H*H*(2*la-LAM)+1e-7 and (H/2 not in P or P[H]>=4*P[H/2]-1e-7); bad+=not ok
    print("E3 quantum slab 2x3 U/J=1 g2J=1 H=%g: LAM %.5f lambda %.5f lower %.5f, spread of B along the surface %.1e ok=%s"%(H,LAM,la,lo,np.ptp(B),ok),flush=True)
print("   linear response value",depth(S2.Pi(UJ,s)[0],1.))
# E4 bulk response on the torus 4x3 (cut 1): representation, decay bound, comparison with London
for UJ in (6.,16.):
    Pm,g,S=T.Pi(UJ,1.); K=4; m=np.arange(K); Sm=S[0]; q=np.linspace(0,1,2001); M=np.array([q**i+q**(K-i) for i in range(3)]); M[0,0]=1
    res=nnls(M,Sm[:3])[1]
    for g2 in (.3,3.):
        k=2*np.pi*m/K; Pk=np.array([(Pm[0]*np.cos(x*m)).sum() for x in k]); z=2-2*np.cos(k); a=np.array([(np.cos(k*i)/(z/g2+Pk)).sum()/K for i in m]); a0=np.array([(np.cos(k*i)/(z/g2+g[0])).sum()/K for i in m])
        b=a[:2]-a[1:3]; bd=1/(Pk[0]*(np.arange(2)+1)**2); ok=(b<=bd+1e-9).all() and (a>=a0-1e-9).all() and res<1e-6; bad+=not ok
        print("E4 torus 4x3 U/J=%g g2J=%g S(m) %s fit residual %.1e b/bound %s a/London %s ok=%s"%(UJ,g2,np.round(Sm[:3],6),res,np.round(b/bd,4),np.round(a[:3]/a0[:3],4),ok))
print("RESULT quantum violations",int(bad),"mem MB %d"%mem(),time.ctime())

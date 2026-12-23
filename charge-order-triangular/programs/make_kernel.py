# How the certificates were found (not part of the proof): linear programme for (P,Q).
# usage: make_kernel.py scan d R0 m1 m2 ...  |  make_kernel.py write d R0 m output.txt
# used with (d,R0,m) = (1,16,3), (1.5,26,6), (2,34,9), (3,48,15), (4,64,21), (5,76,27)
import sys, numpy as np
from scipy.special import k0
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix
D=10**12
A=[(0,0),(1,0),(0,1)]
def gd(i,j): return max(abs(i),abs(j),abs(i+j))
def Vg(r,d):
    n=np.arange(1,600,2); return (2/d)*k0(np.multiply.outer(np.asarray(r,float),n)*np.pi/(2*d)).sum(-1)
def sq(s): return s[0]**2+s[0]*s[1]+s[1]**2
def pts(R): return [(i,j) for i in range(-R,R+1) for j in range(-R,R+1) if gd(i,j)<=R]
rot=lambda p:(-p[1],p[0]+p[1])
def orbP(r):
    o=set(); p=r
    for _ in range(6): o|={p,(p[1],p[0])}; p=rot(p)
    return o
def orbQ(z):
    p=(3*z[0]-2,3*z[1]-2); o=set()
    for _ in range(3):
        for q in (p,(p[1],p[0])): o.add(((q[0]+2)//3,(q[1]+2)//3))
        p=rot(rot(p))
    return o
duu=lambda r:min(gd(r[0]+a[0]-b[0],r[1]+a[1]-b[1]) for a in A for b in A)
dud=lambda z:min(gd(z[0]-a[0]-b[0],z[1]-a[1]-b[1]) for a in A for b in A)
chi=lambda r:1.0 if (r[0]-r[1])%3==0 else -0.5
def orbs(L,f):
    idx={}; reps=[]
    for p in L:
        if p in idx: continue
        o=f(p)
        for q in o: idx[q]=len(reps)
        reps.append((p,sorted(o)))
    return idx,reps
def setup(d,R0):
    V1=float(Vg(1,d)); sidx,S=orbs(pts(R0),orbP); pidx,P=orbs(pts(R0-1),orbP)
    ok={z for z in pts(R0) if all(gd(z[0]-a[0]-b[0],z[1]-a[1]-b[1])<=R0 for a in A for b in A)}
    ok={z for z in ok if orbQ(z)<=ok}; qidx,Q=orbs(sorted(ok),orbQ)
    I,J,X=[],[],[]
    for k,(s,_) in enumerate(S):
        for a in A:
            for b in A:
                r=(s[0]+a[0]-b[0],s[1]+a[1]-b[1])
                if r in pidx: I.append(k);J.append(pidx[r]);X.append(1.0)
                for g in (1,-1):
                    z=(g*s[0]+a[0]+b[0],g*s[1]+a[1]+b[1])
                    if z in qidx: I.append(k);J.append(len(P)+qidx[z]);X.append(0.5)
    M=coo_matrix((X,(I,J)),shape=(len(S),len(P)+len(Q))).tocsr()
    vals=Vg([np.sqrt(sq(s)) if s!=(0,0) else 1 for s,_ in S],d)/V1
    rhs=vals.copy(); k0_=[k for k,(s,_) in enumerate(S) if s==(0,0)][0]; rhs[k0_]=0
    rhs[k0_]=-sum(rhs[k]*chi(s)*len(o) for k,(s,o) in enumerate(S))
    return M,rhs,S,P,Q
ALPHA=3/11
def kappa(m):          # needs m>=3
    s=m+2; ku=s*s+16*s/3-1; kR=4*(m+1)+64/6
    return (6+2*np.sqrt(kR/2)-.5+2*np.sqrt(ALPHA*ku)-ALPHA,)
def tail(d,R0):
    R=R0+int(14*d)+10; g=np.arange(R0+1,R+1); V1=float(Vg(1,d))
    # sites with hex norm g: 6g, |s|>=g sqrt3/2
    L=[(g_,sq((g_-i,i))) for g_ in g for i in range(g_)]
    G=np.array([x[0] for x in L]); v=Vg(np.sqrt([x[1] for x in L]),d)/V1
    return 3.75*6*((v*(G+1)).sum()+v.sum())
def solve(d,m,st):
    M,rhs,S,P,Q=st; nv=M.shape[1]
    mult=np.array([len(o) for _,o in P+Q],float); dist=np.array([duu(p) for p,_ in P]+[dud(p) for p,_ in Q])
    far=(dist>m)*mult; w=np.maximum(dist-2*m-1,0)+np.maximum(dist-2*m+1,0); B=3.0*w*mult
    c=np.concatenate([B+1e-7*mult*(1+dist),B+1e-7*mult*(1+dist),[1.0]])
    Aeq=hstack([M,-M,csr_matrix((M.shape[0],1))]).tocsr()
    Aub=csr_matrix(np.array([np.concatenate([far,far/2,[-1]]),np.concatenate([far/2,far,[-1]])]))
    r=linprog(c,A_ub=Aub,b_ub=[0,0],A_eq=Aeq,b_eq=rhs,bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    x=r.x[:nv]-r.x[nv:2*nv]
    from scipy.sparse.linalg import splu
    from scipy.sparse import diags
    Wt=diags(1/(1e-3+B/mult+(dist>m))**2); MM=splu((M@Wt@M.T).tocsc())
    for _ in range(3): x=x+Wt@(M.T@MM.solve(rhs-M@x))          # exact equalities up to rounding
    a1=.5*(far*(2*np.maximum(x,0)+np.maximum(-x,0))).sum(); a2=.5*(far*(np.maximum(x,0)+2*np.maximum(-x,0))).sum()
    return max(a1,a2),(B*abs(x)).sum(),x
def c1M(d,st=None):
    R=int(max(14,14*d)); P=[p for p in pts(R) if p!=(0,0)]; V=Vg([np.sqrt(sq(p)) for p in P],d)/float(Vg(1,d))
    return sum(v*((-1)**p[0]-chi(p)) for v,p in zip(V,P))   # ratio at the M point k=(pi,0)
if __name__=="__main__":
    d=float(sys.argv[2]); R0=int(sys.argv[3]); st=setup(d,R0); c1=c1M(d); tl=tail(d,R0)
    for m in ([int(sys.argv[4])] if sys.argv[1]=="write" else map(int,sys.argv[4:])):
        a,b,x=solve(d,m,st); k=kappa(m); net=.99*c1/4-a-b-tl
        print("d=%g R0=%d m=%d c1/V=%.5f A=%.5f B=%.5f tail=%.1e net=%.5f kappa=%.2f  t0/V=%.6f = 1/%.0f"%(d,R0,m,c1,a,b,tl,net,k[0],net/(k[0]+2.243),(k[0]+2.243)/net),flush=True)
    if sys.argv[1]=="write":
        P,Q=st[3],st[4]; X=[int(round(v*D)) for v in x]
        f=open(sys.argv[-1],"w")
        a=[(p,X[i]) for i,(p,_) in enumerate(P) if X[i]]; b=[(q,X[len(P)+i]) for i,(q,_) in enumerate(Q) if X[len(P)+i]]
        print(d,m,R0,D,len(a),len(b),file=f)
        for p,c in a+b: print(p[0],p[1],c,file=f)
        f.close()

"""attempts to break a certificate with k = 4: exact energies of rings and of open undoped segments with the operators Y; own sparse code in the S_z basis. usage: PYTHONPATH=.. python3 break1.py CERTIFICATE (needs ./tjed)"""
import sys,subprocess; from program_b import *
from scipy.sparse.linalg import eigsh,LinearOperator
C=load(sys.argv[1]); tl,tp,Jl,Jp=C["P"]; k,n1,eh=C["k"],C["n1"],C["ehat"]; lo=C["cT"]+C["muo"]-(2*n1+1)*eh
def ed(n,per,h,s,P=C["P"]): return float(subprocess.run(["./tjed",str(n),str(per)]+[str(x) for x in P]+[str(h),str(s),"200"],capture_output=True,text=True,env={"BIG":"1"}).stdout)
print("claims: E1-E0 >=",round(lo,5)," E2-E0 <=",C["c2"],flush=True)
E0={}
for L in (4,6,8):
    e0=ed(L,1,0,0); E0[L]=e0; e1=ed(L,1,1,1)-e0; e2=ed(L,1,2,0)-e0; e2t=ed(L,1,2,2)-e0; print("ring",L,"E1-E0 %.5f (>= %s) E2-E0 %.5f (<= %s) spin-1 pair %.5f binding %.5f E0/L %.6f"%(e1,e1>=lo,e2,e2<=C["c2"],e2t,2*e1-e2,e0/L),flush=True)
for L in (5,7):
    e0=ed(L,1,0,0); e1=ed(L,1,1,1)-e0; e2=ed(L,1,2,0)-e0; print("ODD ring",L,"E1-E0 %.5f E2-E0 %.5f binding %.5f E0/L %.6f"%(e1,e2,2*e1-e2,e0/L),flush=True)
for L in (4,5,6,7,8):
    e0=ed(L,0,0,0); e1=ed(L,0,1,1)-e0; e2=ed(L,0,2,0)-e0; print("open",L,"E1-E0 %.5f E2-E0 %.5f binding %.5f"%(e1,e2,2*e1-e2),flush=True)
# open undoped segment of N rungs with -Y^R at the left end and -Y^L at the right end
b=k-1; nb=2*b; Yc=fullop(nb,C["Y"]); ref=[2*(b-1-x//2)+x%2 for x in range(nb)]
def full(Yf):  # dense 2^nb
    M=np.zeros((2**nb,)*2)
    for m in Yf: s=sec(nb,m); M[np.ix_(s,s)]=Yf[m]
    return M
def mirror(F): # spins reversed rungwise
    g=np.zeros(2**nb,int)
    for i in range(nb): g|=((np.arange(2**nb)>>i)&1)<<ref[i]
    G=np.empty_like(F); G[np.ix_(g,g)]=F; return G
def seg(N,YR,YL,ring=False):
    n=2*N; tb=[(2*x,2*x+1,Jp) for x in range(N)]+[(2*x+l,2*x+2+l,Jl) for x in range(N-1) for l in (0,1)]+([(2*N-2+l,l,Jl) for l in (0,1)] if ring else [])
    s=sec(n,0); ex=[exch(n,0,i,j)+(J,) for i,j,J in tb]
    def app(v):
        v=v.ravel(); y=np.zeros_like(v)
        for bb,t,J in ex: y+=J/2*(v[t]-v)*bb
        if YR is not None:
            f=np.zeros(2**n); f[s]=v; g=f.reshape(2**(n-nb),2**nb)@YR.T; h=(YL@f.reshape(2**nb,2**(n-nb))); y-=(g.ravel()+h.ravel())[s]
        return y
    return eigsh(LinearOperator((len(s),)*2,matvec=app,dtype=float),k=1,which='SA',tol=1e-10,return_eigenvectors=False)[0]
YR=full(Yc); YL=mirror(YR); rng=np.random.default_rng(1)
def rnd():  # random rotation invariant Y : combination of exchange operators and products
    F=np.zeros((2**nb,)*2); s=np.arange(2**nb)
    def P(i,j): b_=((s>>i)&1)!=((s>>j)&1); t=np.where(b_,s^((1<<i)|(1<<j)),s); Q=np.zeros_like(F); Q[t,s]=1; return Q
    for _ in range(4): i,j,p,q=rng.permutation(nb)[:4]; F+=.4*rng.normal()*P(i,j)+.3*rng.normal()*P(i,j)@P(p,q)
    return (F+F.T)/2
r={L:seg(L,None,None,True)/L for L in (4,6,8,10)}; print("E0/L of rings (own code)",r)
for name,(A,B) in [("Y of the certificate",(YR,YL))]+[("random Y %d"%i,(lambda z:(z,mirror(z)))(rnd())) for i in range(5)]:
    e={N:seg(N,A,B) for N in range(3,10)}; bad=[]; mn=9
    for L in (4,6,8,10):
        for h in (2,3,4):
            if L-1>=2*h and L-1 in e: d=e[L-1]-e[2*h]-(L-1-2*h)*r[L]; mn=min(mn,d); bad+= [(L,h)] if d<-1e-8 else []
    print(name,"min of E(L-1)-E(2n')-(L-1-2n')r(L):",round(mn,6),"violations",bad,flush=True)
A,B=rnd(),rnd(); e=lambda a,b_,N:seg(N,a,b_); d=2*e(A,mirror(B),6)-e(A,mirror(A),6)-e(B,mirror(B),6); d2=[2*e(A,B,6)-e(A,A,6)-e(B,B,6) for A,B in [(rnd(),rnd()) for _ in range(6)]]; print("mirror inequality with different ends:",round(d,5),"; wrong variant without mirror, min:",round(min(d2),5))

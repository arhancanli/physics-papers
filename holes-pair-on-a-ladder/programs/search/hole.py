"""one hole, new scheme without localisation: for a hole on rung j the other rungs form an open undoped ladder; its Hamiltonian is bounded below by
Y^R (b=k-1 rungs right of the hole) + Y^L (mirror image) + constant.  E(1)-E(0) >= c_T + E_open(2n';Y,Y) - (2n'+1) ehat."""
import numpy as np, sys, pickle, time
from su2lib import *; from lti import smooth; from ring import Ring; from pair import Hwin0
from scipy.optimize import minimize
def permS(m,S,g):
    C=np.eye(len(paths(m,S))); cur=list(g)
    for a in range(m):
        for b in range(m-1-a):
            if cur[b]>cur[b+1]: cur[b],cur[b+1]=cur[b+1],cur[b]; C=left(m,S,b,C)
    return C
class Hole:
    def __init__(s,k,n1,tl,tp,Jl,Jp):
        s.k=k; s.b=b=k-1; s.n1=n1; s.P=(tl,tp,Jl,Jp); s.n=n=2*k-1; s.nm=n-2; s.Ss=spins(n); s.Sx=spins(s.nm); s.nb=2*b; s.Sy=spins(s.nb)
        s.eps=(1,-1) if tp!=0 else (1,); s.dx=[(k-1)*len(paths(s.nm,S)) for S in s.Sx]; s.dy=[len(paths(s.nb,S)) for S in s.Sy]
        s.q={S:permS(s.nb,S,[x^1 for x in range(s.nb)]) for S in s.Sy}; s.r={S:permS(s.nb,S,[2*(b-1-x//2)+x%2 for x in range(s.nb)]) for S in s.Sy}
        s.h={};s.U={};s.PL={}; pos=lambda j,x,l: 2*x+l-(1 if (x>j or (x==j and l==1)) else 0)
        for S in s.Ss:
            f=len(paths(n,S)); I=np.eye(f); H=np.zeros((k*f,k*f)); D=np.zeros((k*f,k*f)); U=np.zeros((k*f,k*f))
            for j in range(k):
                bl=slice(j*f,(j+1)*f); M=np.zeros((f,f))
                for x in (j-1,j):   # leg bonds of the electron next to the hole
                    if 0<=x<k-1: M+=Jl/(k-1)*(swap(n,S,pos(j,x,1),pos(j,x+1,1))-I)/2
                H[bl,bl]=M; T=I.copy()
                for y in range(k):
                    if y!=j: T=T@(-swap(n,S,pos(j,y,0),pos(j,y,1)))
                D[bl,bl]=-tp/k*T
                if j+1<k: C=cyc(n,S,2*j+1,2*j); b2=slice((j+1)*f,(j+2)*f); H[b2,bl]+=tl/(k-1)*C; H[bl,b2]+=tl/(k-1)*C.T
                jj=(j-1)%k; U[jj*f:(jj+1)*f,bl]=cyc(n,S,0,n-1) if j==0 else cyc(n,S,0,n-1)@cyc(n,S,0,n-1)
            s.h[S]=(H,D); s.U[S]=U; s.PL[S]=np.kron(np.eye(k),-swap(n,S,n-2,n-1))
        s.R=Ring(n1,Jl); s.R.Pi=s.R.Pi[2:]; s.H1={S:Hwin0(n1,S,Jl,Jp) for S in s.R.Ss}; s.x=None
        s.ny=sum(d*d for d in s.dy); s.nx=len(s.eps)*sum(d*d for d in s.dx)
        s.gi={S:[(Sp,np.concatenate([j*len(paths(n,S))+ix for j in range(k-1)])) for Sp,ix in groups(n,S,s.nm)] for S in s.Ss}
    def unY(s,v):
        Y={};o=0
        for S,d in zip(s.Sy,s.dy): A=v[o:o+d*d].reshape(d,d); A=(A+A.T)/2; q=s.q[S]; Y[S]=(A+q@A@q.T)/2; o+=d*d
        return Y
    def unX(s,v):
        out=[];o=0
        for _ in s.eps:
            X={}
            for S,d in zip(s.Sx,s.dx): A=v[o:o+d*d].reshape(d,d); X[S]=(A+A.T)/2; o+=d*d
            out.append(X)
        return out
    def windows(s,Y,Xs):
        out={}
        for S in s.Ss:
            f=len(paths(s.n,S)); N=s.k*f; A=np.zeros((N,N)); B=np.zeros((N,N)); YL=np.zeros((N,N)); YR=np.zeros((N,N)); o=(s.k-1)*f
            for Sp,ix in s.gi[S]:
                A[np.ix_(ix,ix)]+=Xs[0][Sp]
                if len(Xs)>1: B[np.ix_(ix,ix)]+=Xs[1][Sp]
            for Sp,ix in groups(s.n,S,s.n-1): r=s.r[Sp]; YL[np.ix_(o+ix,o+ix)]+=r@Y[Sp]@r.T; YR[np.ix_(o+ix,o+ix)]+=Y[Sp]
            U=s.U[S]; base=s.h[S][0]+YL+U.T@YR@U
            if len(Xs)>1: B=B@s.PL[S]; B=(B+B.T)/2
            for e in s.eps: E=A+e*B; out[(S,e)]=base+e*s.h[S][1]+E-U.T@E@U
        return out
    def grad(s,rho):
        GX=[{S:np.zeros((d,d)) for S,d in zip(s.Sx,s.dx)} for _ in s.eps]; GY={S:np.zeros((d,d)) for S,d in zip(s.Sy,s.dy)}
        for (S,e),r in rho.items():
            if r is None: continue
            f=len(paths(s.n,S)); U=s.U[S]; ru=U@r@U.T; r2=r-ru; o=(s.k-1)*f
            for Sp,ix in s.gi[S]: GX[0][Sp]+=r2[np.ix_(ix,ix)]
            if len(s.eps)>1:
                r3=e*r2@s.PL[S]; r3=(r3+r3.T)/2
                for Sp,ix in s.gi[S]: GX[1][Sp]+=r3[np.ix_(ix,ix)]
            for Sp,ix in groups(s.n,S,s.n-1): R=s.r[Sp]; GY[Sp]+=R.T@r[np.ix_(o+ix,o+ix)]@R+ru[np.ix_(o+ix,o+ix)]
        return GY,GX
    def blockA(s,Y):
        A={}
        for S in s.R.Ss:
            M=s.H1[S].copy()
            for Sp,ix in groups(2*s.n1,S,s.nb): M[np.ix_(ix,ix)]-=Y[Sp]
            A[S]=M
        return A
    def open(s,Y,tol=1e-11):
        e,x=s.R.low(s.blockA(Y),v=s.x,tol=tol); s.x=x; M=s.R.mat(x); G={S:np.zeros((d,d)) for S,d in zip(s.Sy,s.dy)}
        for S in s.R.Ss:
            rr=M[S]@M[S].T+M[S].T@M[S]
            for Sp,ix in groups(2*s.n1,S,s.nb): G[Sp]-=rr[np.ix_(ix,ix)]
        return e,G
    def F(s,v,beta):
        Y=s.unY(v[:s.ny]); Xs=s.unX(v[s.ny:]); val,rho,lo=smooth(s.windows(Y,Xs),beta); eo,G=s.open(Y); GY,GX=s.grad(rho); g=[]
        for S in s.Sy: a=s.k*GY[S]+G[S]; a=(a+a.T)/2; q=s.q[S]; g.append(((a+q.T@a@q)/2).ravel())
        for X in GX: g+=[(s.k*X[S]).ravel() for S in s.Sx]
        return s.k*val+eo,np.concatenate(g),s.k*lo+eo
    def start(s,X0):
        k=s.k;b=s.b; Y={}; tl,tp,Jl,Jp=s.P
        for S in s.Sy:
            M=-X0[S].copy(); I=np.eye(len(M))
            for i in range(1,b+1): M+=(1-i/k)*Jp*(swap(s.nb,S,2*i-2,2*i-1)-I)/2
            for i in range(1,b):
                for l in (0,1): M+=(1-i/(k-1))*Jl*(swap(s.nb,S,2*i-2+l,2*i+l)-I)/2
            Y[S]=M
        return np.concatenate([Y[S].ravel() for S in s.Sy]+[np.zeros(s.nx)])
    def solve(s,v,sched,ehat,log=True,out=None,meta=None):
        best=[-1e9,v]; t=time.time()
        for beta,it in sched:
            def f(z):
                val,g,lo=s.F(z,beta)
                if lo>best[0]: best[0]=lo;best[1]=z.copy()
                return -val,-g
            r=minimize(f,best[1],jac=True,method="L-BFGS-B",options=dict(maxiter=it,maxcor=15,maxfun=2*it,ftol=1e-14,gtol=1e-9))
            if log: print("   beta",beta,"nit",r.nit,"E1-E0 >=",round(best[0]-(2*s.n1+1)*ehat,6),"%.0fs"%(time.time()-t),flush=True)
            if out: pickle.dump((s.k,s.n1,s.P,ehat,best[0]-(2*s.n1+1)*ehat,best[1],meta),open(out,"wb"))
        return best[0]-(2*s.n1+1)*ehat,best[1]
if __name__=="__main__":
    a=sys.argv; k,n1=int(a[1]),int(a[2]); P=tuple(map(float,a[3:7])); ehat=float(a[7]); sched=[tuple(map(float,x.split(":"))) for x in a[8].split(",")]; sched=[(b,int(i)) for b,i in sched]
    from lti import LTI0,h0
    L=LTI0(k); lo,v=L.solve(h0(k,P[2],P[3]),it=400,betas=(100,1000,8000)); H=Hole(k,n1,*P); c,v=H.solve(H.start(L.unpack(v)),sched,ehat,out=a[9]); print("RESULT",a[1:8],"E1-E0 >=",c,flush=True)

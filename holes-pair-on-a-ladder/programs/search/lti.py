"""Local certificates (floating point) for the two-leg t-J ladder. Window of k rungs.
undoped: h + X - tX >= e ; one hole (frame: hole on leg 1, sector eps of the exchange of the legs of the window): h + X1 - tX1 >= e + c/k on one-hole states."""
import numpy as np, sys, time, os
from su2lib import *
from scipy.optimize import minimize
def h0(k,Jl,Jp,wr=None,wl=None):
    """undoped window Hamiltonian, weights: rungs 1/k, leg bonds 1/(k-1)"""
    n=2*k; out={}
    for S in spins(n):
        d=len(paths(n,S)); M=np.zeros((d,d)); I=np.eye(d)
        for x in range(k): M+=Jp/k*(swap(n,S,2*x,2*x+1)-I)/2
        for x in range(k-1):
            for l in (0,1): M+=Jl/(k-1)*(swap(n,S,2*x+l,2*x+2+l)-I)/2
        out[S]=M
    return out
def rot0(k):  # first rung to the end
    n=2*k; return {S:cyc(n,S,0,n-1)@cyc(n,S,0,n-1) for S in spins(n)}
def smooth(blocks,beta):
    """value -1/beta log sum tr exp(-beta M), and the density blocks, and the true minimum"""
    ev={}; lo=1e9
    for key,M in blocks.items():
        w,V=np.linalg.eigh(M); ev[key]=(w,V); lo=min(lo,w[0])
    Z=0
    for w,V in ev.values(): Z+=np.exp(-beta*(w-lo)).sum()
    rho={}
    for key,(w,V) in ev.items():
        p=np.exp(-beta*(w-lo))/Z; m=p>1e-14; rho[key]=(V[:,m]*p[m])@V[:,m].T if m.any() else None
    return lo-np.log(Z)/beta,rho,lo
class LTI0:
    def __init__(s,k,m=None):
        s.k=k; s.n=2*k; s.m=2*k-2; s.U=rot0(k); s.Ss=spins(s.n); s.Sx=spins(s.m); s.dx=[len(paths(s.m,S)) for S in s.Sx]
    def unpack(s,v):
        X={};o=0
        for S,d in zip(s.Sx,s.dx): A=v[o:o+d*d].reshape(d,d); X[S]=(A+A.T)/2; o+=d*d
        return X
    def size(s): return sum(d*d for d in s.dx)
    def embed(s,X,S):
        d=len(paths(s.n,S)); M=np.zeros((d,d))
        for Sp,ix in groups(s.n,S,s.m): M[np.ix_(ix,ix)]+=X[Sp]
        return M
    def tilde(s,h,X):
        out={}
        for S in s.Ss:
            E=s.embed(X,S); U=s.U[S]; out[S]=h[S]+E-U.T@E@U
        return out
    def grad(s,rho):
        G={S:np.zeros((d,d)) for S,d in zip(s.Sx,s.dx)}
        for S,r in rho.items():
            if r is None: continue
            U=s.U[S]; r2=r-U@r@U.T
            for Sp,ix in groups(s.n,S,s.m): G[Sp]+=r2[np.ix_(ix,ix)]
        return np.concatenate([G[S].ravel() for S in s.Sx])
    def solve(s,h,betas=(50,200,1000,4000),it=150,v=None,log=None):
        v=np.zeros(s.size()) if v is None else v; best=(-1e9,v)
        for b in betas:
            def f(z):
                nonlocal best
                val,rho,lo=smooth(s.tilde(h,s.unpack(z)),b)
                if lo>best[0]: best=(lo,z.copy())
                return -val,-s.grad(rho)
            r=minimize(f,best[1],jac=True,method="L-BFGS-B",options=dict(maxiter=it,maxcor=20,maxfun=it*2)); 
            if log: print("   beta",b,"lam",best[0],"nit",r.nit,flush=True)
        return best
class LTI1:
    """one hole. frame hole on leg 1 at rung j=0..k-1, electrons in the order of the sites 2x+leg. eps=+-1 sector of the leg exchange of the window."""
    def __init__(s,k,tl,tp,Jl,Jp,X0,e0k):
        s.k=k; s.n=n=2*k-1; s.nm=n-2; s.Ss=spins(n); s.Sx=spins(s.nm); s.X0=X0; s.tp=tp
        s.eps=(1,-1) if tp!=0 else (1,)
        s.dx=[(k-1)*len(paths(s.nm,S)) for S in s.Sx]; s.h={}; s.U={}; s.PL={}
        for S in s.Ss:
            f=len(paths(n,S)); I=np.eye(f); H=np.zeros((k*f,k*f)); D=np.zeros((k*f,k*f)); U=np.zeros((k*f,k*f)); 
            pos=lambda j,x,l: 2*x+l-(1 if (x>j or (x==j and l==1)) else 0)
            for j in range(k):
                b=slice(j*f,(j+1)*f); M=np.zeros((f,f))
                for x in range(k):
                    if x!=j: M+=Jp/k*(swap(n,S,pos(j,x,0),pos(j,x,1))-I)/2
                for x in range(k-1):
                    M+=Jl/(k-1)*(swap(n,S,pos(j,x,1),pos(j,x+1,1))-I)/2
                    if j not in (x,x+1): M+=Jl/(k-1)*(swap(n,S,pos(j,x,0),pos(j,x+1,0))-I)/2
                H[b,b]=M
                T=I.copy()
                for y in range(k):
                    if y!=j: T=T@(-swap(n,S,pos(j,y,0),pos(j,y,1)))
                D[b,b]=-tp/k*T
                if j+1<k: # electron at (j+1,leg1) moves to (j,leg1): place 2j+1 -> 2j, passes one electron: sign -1; amplitude -t*(-1)
                    C=cyc(n,S,2*j+1,2*j); b2=slice((j+1)*f,(j+2)*f); H[b2,b]+=tl/(k-1)*C; H[b,b2]+=tl/(k-1)*C.T
                U[b,b]=cyc(n,S,0,n-1) if j==0 else cyc(n,S,0,n-1)@cyc(n,S,0,n-1)
            # after the rotation the hole block j holds window position j-1 (j>=1), block 0 = hole in the outer rung
            Pm=np.zeros((k*f,k*f)); 
            for j in range(k):
                jj=(j-1)%k; Pm[jj*f:(jj+1)*f,j*f:(j+1)*f]=np.eye(f)
            s.U[S]=Pm@U
            s.h[S]=(H,D); s.PL[S]=-swap(n,S,n-2,n-1)
        s.e0k=e0k; s.E0={}
        for S in s.Ss: # X0 part: hole in the outer (last) rung
            f=len(paths(n,S)); M=np.zeros((k*f,k*f)); o=(k-1)*f
            for Sp,ix in groups(n,S,n-1): M[np.ix_(o+ix,o+ix)]+=X0[Sp]
            U=s.U[S]; s.E0[S]=M-U.T@M@U
    def size(s): return len(s.eps)*sum(d*d for d in s.dx)
    def unpack(s,v):
        out=[];o=0
        for _ in s.eps:
            X={}
            for S,d in zip(s.Sx,s.dx): A=v[o:o+d*d].reshape(d,d); X[S]=(A+A.T)/2; o+=d*d
            out.append(X)
        return out
    def gidx(s,S):
        f=len(paths(s.n,S)); return [(Sp,np.concatenate([j*f+ix for j in range(s.k-1)])) for Sp,ix in groups(s.n,S,s.nm)]
    def tilde(s,v):
        Xs=s.unpack(v); out={}
        for S in s.Ss:
            f=len(paths(s.n,S)); N=s.k*f; A=np.zeros((N,N)); B=np.zeros((N,N))
            for Sp,ix in s.gidx(S):
                A[np.ix_(ix,ix)]+=Xs[0][Sp]
                if len(Xs)>1: B[np.ix_(ix,ix)]+=Xs[1][Sp]
            U=s.U[S]
            if len(Xs)>1:
                P=np.kron(np.eye(s.k),s.PL[S]); B=B@P; B=(B+B.T)/2
            for e in s.eps:
                E=A+e*B; out[(S,e)]=s.h[S][0]+e*s.h[S][1]+s.E0[S]+E-U.T@E@U
        return out
    def grad(s,rho):
        G=[{S:np.zeros((d,d)) for S,d in zip(s.Sx,s.dx)} for _ in s.eps]
        for (S,e),r in rho.items():
            if r is None: continue
            U=s.U[S]; r2=r-U@r@U.T
            for Sp,ix in s.gidx(S): G[0][Sp]+=r2[np.ix_(ix,ix)]
            if len(s.eps)>1:
                P=np.kron(np.eye(s.k),s.PL[S]); r3=e*r2@P; r3=(r3+r3.T)/2
                for Sp,ix in s.gidx(S): G[1][Sp]+=r3[np.ix_(ix,ix)]
        return np.concatenate([G[a][S].ravel() for a in range(len(s.eps)) for S in s.Sx])
    solve_h=None
    def solve(s,betas=(20,100,400,1500),it=150,v=None,log=None):
        v=np.zeros(s.size()) if v is None else v; best=(-1e9,v)
        for b in betas:
            def f(z):
                nonlocal best
                val,rho,lo=smooth(s.tilde(z),b)
                if lo>best[0]: best=(lo,z.copy())
                return -val,-s.grad(rho)
            r=minimize(f,best[1],jac=True,method="L-BFGS-B",options=dict(maxiter=it,maxcor=12,maxfun=it*2))
            if log: print("   beta",b,"c",s.k*(best[0]-s.e0k),"nit",r.nit,flush=True)
        return s.k*(best[0]-s.e0k),best[1]
if __name__=="__main__":
    k=int(sys.argv[1]); tl,tp,Jl,Jp=map(float,sys.argv[2:6]); it=int(sys.argv[6]) if len(sys.argv)>6 else 150; t0=time.time()
    L=LTI0(k); lo,v=L.solve(h0(k,Jl,Jp),it=it,log=1); print("k",k,"undoped e_k",lo,"time",time.time()-t0,flush=True)
    if len(sys.argv)>7: L1=LTI1(k,tl,tp,Jl,Jp,L.unpack(v),lo); c,v1=L1.solve(it=it,log=1); print("RESULT",sys.argv[1:6],"e_k",lo,"c1",c,"time",time.time()-t0,flush=True)

"""pair operator B on w rungs; local operators N,D on a window of k rungs with <sum B*[H,t_r B]> = <N>, <sum B* t_r B> = <D> in every translation invariant eigenstate."""
import numpy as np, itertools, sys, time, pickle
from su2lib import *
def pos2(p,s): return s-(s>p[0])-(s>p[1])
def prs(k): return list(itertools.combinations(range(2*k),2))
def symw(k,B,g):
    """g B g^-1 on a window of k rungs. B: dict (pair,S)-> matrix f(2k-2,S) x f(2k,S)"""
    n=2*k; out={}
    def perm(S,m,order):
        C=np.eye(len(paths(m,S))); sg=1; cur=list(order)
        for a in range(m):
            for b in range(m-1-a):
                if cur[b]>cur[b+1]: cur[b],cur[b+1]=cur[b+1],cur[b]; C=adj(m,S,b)@C; sg=-sg
        return C,sg
    for (p,S),M in B.items():
        q=tuple(sorted((g[p[0]],g[p[1]]))); C0,s0=perm(S,n,[g[s] for s in range(n)])
        el=[g[s] for s in range(n) if s not in p]; C2,s2=perm(S,n-2,list(np.argsort(np.argsort(el))))
        out[(q,S)]=out.get((q,S),0)+s0*s2*C2@M@C0.T
    return out
def symmetrize(k,B):
    leg=[s^1 for s in range(2*k)]; ref=[2*(k-1-s//2)+s%2 for s in range(2*k)]
    A=symw(k,B,leg); B={q:(B.get(q,0)+A.get(q,0))/2 for q in set(B)|set(A)}
    A=symw(k,B,ref); return {q:(B.get(q,0)+A.get(q,0))/2 for q in set(B)|set(A)}
def lift(w,B,k,a):
    """t_a B on a window of k rungs: dict S -> {pair: matrix f(2k-2,S) x f(2k,S)} , B sits on rungs a..a+w-1. spins left of B are carried through by a cyclic rotation"""
    n=2*k; out={}
    for S in spins(n):
        if S>n-2: continue
        R0=np.eye(len(paths(n,S)));  # move the first 2a spins to the end
        for _ in range(2*a): R0=cyc(n,S,0,n-1)@R0
        R2=np.eye(len(paths(n-2,S)))
        for _ in range(2*a): R2=cyc(n-2,S,0,n-3)@R2
        G0={}; G2={}
        for Sp,ix in groups(n,S,2*w): G0.setdefault(Sp,[]).append(ix)
        for Sp,ix in groups(n-2,S,2*w-2): G2.setdefault(Sp,[]).append(ix)
        d={}
        for (p,Sp),M in B.items():
            if Sp not in G0 or Sp not in G2: continue
            T=np.zeros((len(paths(n-2,S)),len(paths(n,S))))
            for ix,jx in zip(G0[Sp],G2[Sp]): T[np.ix_(jx,ix)]+=M
            q=(p[0]+2*a,p[1]+2*a); d[q]=d.get(q,0)+R2.T@T@R0
        out[S]=d
    return out
def Hwin0(k,S,Jl,Jp):
    n=2*k; f=len(paths(n,S)); I=np.eye(f); M=np.zeros((f,f))
    for x in range(k): M+=Jp*(swap(n,S,2*x,2*x+1)-I)/2
    for x in range(k-1):
        for l in (0,1): M+=Jl*(swap(n,S,2*x+l,2*x+2+l)-I)/2
    return M
def happ2(k,S,d,tl,tp,Jl,Jp,tJ=None):
    """H on the two-hole window applied to {pair: matrix}"""
    n=2*k; m=n-2; f=len(paths(m,S)); I=np.eye(f); y={}
    bonds=[(2*x,2*x+1,tp,Jp) for x in range(k)]+[(2*x+l,2*x+2+l,tl,Jl) for x in range(k-1) for l in (0,1)]
    for p,v in d.items():
        D=np.zeros((f,f))
        for a,b,t,J in bonds:
            ha,hb=a in p,b in p
            if ha and hb: continue
            if not ha and not hb: D+=J*(swap(m,S,pos2(p,a),pos2(p,b))-I)/2
            elif t!=0:
                fr,to=(b,a) if ha else (a,b); q=tuple(sorted([z for z in p if z!=to]+[fr])); P1=pos2(p,fr); P2=pos2(q,to)
                y[q]=y.get(q,0)-t*(-1)**abs(P1-P2)*(cyc(m,S,P1,P2)@v)
        y[p]=y.get(p,0)+D@v
    return y
def ND(k,w,B,tl,tp,Jl,Jp):
    """N,D on window k (needs k>=2w): r=0..w-1, terms r>0 doubled; averaged over the positions where they fit is not needed (translation invariance)."""
    N={};D={}
    for S in spins(2*k): f=len(paths(2*k,S)); N[S]=np.zeros((f,f)); D[S]=np.zeros((f,f))
    for r in range(w):
        # B on rungs a..a+w-1, t_rB on a+r..a+r+w-1, commutator reaches a+r-1..a+r+w
        lo=0 if r>0 else -1; hi=r+w; span=hi-lo+1; a=(k-span)//2-lo
        B0=lift(w,B,k,a); Br=lift(w,B,k,a+r) if r else B0
        for S in B0:
            H0=Hwin0(k,S,Jl,Jp); h2=happ2(k,S,Br[S],tl,tp,Jl,Jp); f=len(H0); n=np.zeros((f,f)); d=np.zeros((f,f))
            for p,M in B0[S].items():
                if p in h2: n+=M.T@h2[p]
                if p in Br[S]: d+=M.T@Br[S][p]
            n-=d@H0; fac=2 if r else 1; N[S]+=fac*(n+n.T)/2; D[S]+=fac*(d+d.T)/2
    return N,D
def marg(L,k,Jl,Jp):
    """ground state of the ring of L rungs, density blocks on k rungs: rho_S with sum tr rho_S = 1 (weights such that <X>=sum tr rho_S X_S)"""
    n=2*L; f=len(paths(n,0)); I=np.eye(f); M=Hwin0(L,0,Jl,Jp)
    for l in (0,1): M+=Jl*(swap(n,0,2*L-2+l,l)-I)/2
    e,V=np.linalg.eigh(M); o=V[:,0]; rho={}
    for Sp,ix in groups(n,0,2*k): rho[Sp]=rho.get(Sp,0)+np.outer(o[ix],o[ix])
    return e[0],rho
def ev(rho,X): return sum((rho[S]*X[S]).sum() for S in rho)
def optB(w,L,tl,tp,Jl,Jp,k=None):
    """best B on w rungs for the marginal of the ring (k=2w<=L): generalized eigenvalue problem in the coefficients, in the symmetric subspace"""
    k=k or 2*w; E,rho=marg(L,k,Jl,Jp); par=[(p,S,a,b) for p in prs(w) for S in spins(2*w-2) for a in range(len(paths(2*w-2,S))) for b in range(len(paths(2*w,S)))]
    basis=[];seen=[]
    for (p,S,a,b) in par:
        M=np.zeros((len(paths(2*w-2,S)),len(paths(2*w,S)))); M[a,b]=1; B=symmetrize(w,{(p,S):M}); 
        v=np.concatenate([np.ravel(B.get((q,T),np.zeros((len(paths(2*w-2,T)),len(paths(2*w,T)))))) for q in prs(w) for T in spins(2*w-2)])
        for u in seen: v=v-u*(u@v)
        nn=np.linalg.norm(v)
        if nn>1e-7: v=v/nn; 
        else: continue
        for u in seen: v=v-u*(u@v)
        v/=np.linalg.norm(v); seen.append(v)
    def mk(v):
        B={};o=0
        for q in prs(w):
            for T in spins(2*w-2): s=(len(paths(2*w-2,T)),len(paths(2*w,T))); B[(q,T)]=v[o:o+s[0]*s[1]].reshape(s); o+=s[0]*s[1]
        return B
    m=len(seen); K=np.zeros((m,m)); G=np.zeros((m,m)); Bs=[mk(v) for v in seen]
    for r in range(w):
        lo=0 if r>0 else -1; hi=r+w; span=hi-lo+1; a=(k-span)//2-lo; fac=2 if r else 1
        A0={};A1={};AH={}
        for S in rho:
            if S>2*k-2: continue
        L0=[lift(w,B,k,a) for B in Bs]; Lr=[lift(w,B,k,a+r) for B in Bs] if r else L0
        for S in rho:
            if S>2*k-2: continue
            H0=Hwin0(k,S,Jl,Jp); f2=len(paths(2*k-2,S)); pl=prs(k); w_,V_=np.linalg.eigh(rho[S]); ke=w_>1e-13; R=V_[:,ke]*np.sqrt(w_[ke]); Ri=V_[:,ke]/np.sqrt(w_[ke]); HR=(H0@rho[S])@Ri
            def flat(d): return np.concatenate([(d[p] if p in d else np.zeros((f2,R.shape[1]))).ravel() for p in pl])
            c0=np.array([flat({p:M@R for p,M in L[S].items()}) for L in L0]); cr=np.array([flat({p:M@R for p,M in L[S].items()}) for L in Lr]) if r else c0
            ch=np.array([flat(happ2(k,S,{p:M@R for p,M in L[S].items()},tl,tp,Jl,Jp)) for L in Lr]); cH=np.array([flat({p:M@HR for p,M in L[S].items()}) for L in Lr])
            K+=fac*c0@(ch-cH).T; G+=fac*c0@cr.T
    K=(K+K.T)/2; G=(G+G.T)/2; s,U=np.linalg.eigh(G); ke=s>s[-1]*1e-8; T=U[:,ke]/np.sqrt(s[ke]); e,Z=np.linalg.eigh(T.T@K@T); return e[0],mk(sum(c*v for c,v in zip(T@Z[:,0],seen))),m,rho
if __name__=="__main__":
    w,L=int(sys.argv[1]),int(sys.argv[2]); P=list(map(float,sys.argv[3:7])); t=time.time(); e,B,m,rho=optB(w,L,*P); k=2*w
    N,D=ND(k,w,B,*P); print("w",w,"L",L,P,"e2trial",e,"params",m,"check N/D",ev(rho,N)/ev(rho,D),"D",ev(rho,D),"time %.0f"%(time.time()-t)); pickle.dump((P,B,e),open(sys.argv[7],"wb"))

"""best pair operator B on w rungs with a restricted set of hole positions (so that only shifts r=0,1 overlap); marginal of the ring of L rungs on n=w+2 rungs"""
import numpy as np, sys, time, pickle
from su2lib import *; from pair import *
def allowed(w):
    out=[]
    for p in prs(w):
        i,j=sorted((p[0]//2,p[1]//2)); d=j-i
        if w==3: ok=(d>0) or i==1
        elif w==4: ok={0:i in(1,2),1:i==1,2:True,3:True}[d]
        elif w==5: ok={0:i==2,1:i in(1,2),2:i==1,3:True,4:True}[d]
        else: ok=True
        if ok: out.append(p)
    return out
def ringrho(k,Jl,Jp):
    """density blocks of k rungs in the ring of 2k rungs"""
    from ring import Ring; R=Ring(k,Jl); e,x=R.low({S:Hwin0(k,S,Jl,Jp) for S in R.Ss},it=120); M=R.mat(x); return {S:M[S]@M[S].T for S in R.Ss}
class Opt:
    def __init__(s,w,L,P,cut=1e-7):
        s.w=w; s.P=P; tl,tp,Jl,Jp=P; k=s.k=w+2; rho=ringrho(k,Jl,Jp); s.rho=rho; s.al=allowed(w); s.Ss=Ss=spins(2*w-2)
        s.rw=rw={S:np.zeros((len(paths(2*w,S)),)*2) for S in spins(2*w)}
        for S in rho:
            for Sp,ix in groups(2*k,S,2*w): rw[Sp]+=rho[S][np.ix_(ix,ix)]
        s.VV={}
        for S in Ss:
            e,V=np.linalg.eigh(rw[S]); ke=e>cut; s.VV[S]=V[:,ke]/np.sqrt(e[ke])
        s.shapes=[(p,S,len(paths(2*w-2,S)),s.VV[S].shape[1]) for p in s.al for S in Ss]; s.size=sum(a*b for _,_,a,b in s.shapes)
        n=2*k; s.Sr=[S for S in rho if S<=n-2]; s.H0={S:Hwin0(k,S,Jl,Jp) for S in s.Sr}; s.tab={}
        for a in (0,1):
            for S in s.Sr:
                R0=np.eye(len(paths(n,S))); R2=np.eye(len(paths(n-2,S)))
                for _ in range(2*a): R0=cyc(n,S,0,n-1)@R0; R2=cyc(n-2,S,0,n-3)@R2
                G0={};G2={}
                for Sp,ix in groups(n,S,2*w): G0.setdefault(Sp,[]).append(ix)
                for Sp,ix in groups(n-2,S,2*w-2): G2.setdefault(Sp,[]).append(ix)
                s.tab[(a,S)]=(R0,R2,G0,G2)
    def toB(s,z):
        B={};o=0
        for p,S,a,b in s.shapes: B[(p,S)]=z[o:o+a*b].reshape(a,b)@s.VV[S].T; o+=a*b
        return B
    def lift(s,B,a):
        n=2*s.k; out={}
        for S in s.Sr:
            R0,R2,G0,G2=s.tab[(a,S)]; d={}
            for p in s.al:
                T=np.zeros((len(paths(n-2,S)),len(paths(n,S)))); hit=False
                for Sp in s.Ss:
                    if Sp in G0 and Sp in G2 and (p,Sp) in B:
                        hit=True
                        for ix,jx in zip(G0[Sp],G2[Sp]): T[np.ix_(jx,ix)]+=B[(p,Sp)]
                if hit: d[(p[0]+2*a,p[1]+2*a)]=R2.T@T@R0 if a else T
            out[S]=d
        return out
    def adjl(s,a,Y):
        w=s.w; g={(p,S):np.zeros((len(paths(2*w-2,S)),len(paths(2*w,S)))) for p in s.al for S in s.Ss}
        for S in s.Sr:
            R0,R2,G0,G2=s.tab[(a,S)]
            for p in s.al:
                q=(p[0]+2*a,p[1]+2*a)
                if q not in Y[S]: continue
                M=R2@Y[S][q]@R0.T if a else Y[S][q]
                for Sp in s.Ss:
                    if Sp in G0 and Sp in G2:
                        for ix,jx in zip(G0[Sp],G2[Sp]): g[(p,Sp)]+=M[np.ix_(jx,ix)]
        return np.concatenate([(g[(p,S)]@s.VV[S]).ravel() for p,S,_,_ in s.shapes])
    def app(s,z):
        B=s.toB(z); L1=s.lift(B,1); L0=s.lift(B,0); tl,tp,Jl,Jp=s.P; rho=s.rho
        def H(Lx):
            A={};At={};R={}
            for S in s.Sr:
                h2=happ2(s.k,S,Lx[S],tl,tp,Jl,Jp); a={};b={}
                for p in set(h2)|set(Lx[S]):
                    hr=h2[p]@rho[S] if p in h2 else 0; a[p]=hr-(Lx[S][p]@(s.H0[S]@rho[S]) if p in Lx[S] else 0); b[p]=hr-(Lx[S][p]@(rho[S]@s.H0[S]) if p in Lx[S] else 0)
                A[S]=a;At[S]=b;R[S]={p:M@rho[S] for p,M in Lx[S].items()}
            return A,At,R
        A1,A1t,R1=H(L1); A0,A0t,R0=H(L0)
        return (s.adjl(1,A1)+s.adjl(1,A1t))/2+s.adjl(0,A1)+s.adjl(1,A0t), s.adjl(1,R1)+s.adjl(0,R1)+s.adjl(1,R0)
    def sy(s,z):
        w=s.w; B=symmetrize(w,s.toB(z)); return np.concatenate([(B.get((p,S),np.zeros((len(paths(2*w-2,S)),len(paths(2*w,S)))))@s.rw[S]@s.VV[S]).ravel() for p,S,_,_ in s.shapes])
    def run(s,tol=2e-4,maxit=150,seed=1,log=False):
        rng=np.random.default_rng(seed); z=s.sy(rng.normal(size=s.size)); Q=[];KQ=[];GQ=[];e=9
        for it in range(maxit):
            for _ in range(2):
                for q in Q: z=z-q*(q@z)
            nz=np.linalg.norm(z)
            if nz<1e-9: break
            z/=nz; kz,gz=s.app(z); Q.append(z);KQ.append(kz);GQ.append(gz); A=np.array(Q); K=A@np.array(KQ).T; G=A@np.array(GQ).T; K=(K+K.T)/2;G=(G+G.T)/2
            ss,U=np.linalg.eigh(G); ke=ss>1e-7*ss[-1]; T=U[:,ke]/np.sqrt(ss[ke]); ee,Z=np.linalg.eigh(T.T@K@T); y=T@Z[:,0]; e=ee[0]; res=np.array(KQ).T@y-e*(np.array(GQ).T@y); x=A.T@y; rn=np.linalg.norm(res)
            if log and it%10==0: print("   it",it,"e",round(e,6),"res",round(rn,6),flush=True)
            if rn<tol: break
            if len(Q)>=50: Q=[x/np.linalg.norm(x)]; kz,gz=s.app(Q[0]); KQ=[kz];GQ=[gz]
            z=s.sy(res)
        return e,symmetrize(s.w,s.toB(x)),rn
if __name__=="__main__":
    w,L=int(sys.argv[1]),int(sys.argv[2]); P=list(map(float,sys.argv[3:7])); t=time.time(); o=Opt(w,L,P); e,B,rn=o.run(maxit=int(sys.argv[8]) if len(sys.argv)>8 else 150)
    print("w",w,"L",L,P,"e2trial %.5f res %.1e size %d time %.0f"%(e,rn,o.size,time.time()-t),flush=True); pickle.dump((P,B,e),open(sys.argv[7],"wb"))

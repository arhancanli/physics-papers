"""pair operator on w = 5 rungs (window n = 7) with little memory: everything block by block in S, pair by pair."""
import sys,time,pickle,resource; from cone import *; from pairopt import allowed
F=np.float32
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
def low2(R,A,x=None,it=200,m=7,tol=1e-9):
    """restarted Lanczos with m vectors and full orthogonalisation"""
    if x is None:
        W={}
        for S in R.Ss: w,V=np.linalg.eigh(A[S]); W[S]=(w,V)
        m0=min(w[0] for w,_ in W.values()); x=R.vec({S:np.sqrt(S+1)*(V*np.exp(-1.5*(w-m0)))@V.T for S,(w,V) in W.items()})
    x=x/np.linalg.norm(x); eo=9; n=0
    while n<it:
        V=[x];al=[];be=[]
        for i in range(m):
            w=R.vec(R.app(A,R.mat(V[-1]))); n+=1; al.append(w@V[-1])
            for _ in range(2):
                for q in V: w-=q*(q@w)
            b=np.linalg.norm(w); be.append(b)
            if b<1e-13 or i==m-1: break
            V.append(w/b)
        k=len(al); T=np.diag(al)+np.diag(be[:k-1],1)+np.diag(be[:k-1],-1); e,U=np.linalg.eigh(T); x=sum(c*q for c,q in zip(U[:,0],V)); x/=np.linalg.norm(x); res=abs(be[-1]*U[-1,0])
        if res<tol: break
    return e[0],x,res
class Big:
    def __init__(s,w,P,cut=1e-5,x=None):
        s.w=w; s.k=k=w+2; s.P=P; tl,tp,Jl,Jp=P; s.R=R=Ring(k,Jl); s.H={S:Hwin0(k,S,Jl,Jp) for S in R.Ss}; e,x,r=low2(R,s.H,tol=1e-6); s.e0=e; s.x0=x; M=R.mat(x); s.rho={S:M[S]@M[S].T for S in R.Ss}; n=2*k
        s.al=allowed(w); s.Ss=spins(2*w-2); s.Sr=[S for S in R.Ss if S<=n-2]; s.rw={S:np.zeros((len(paths(2*w,S)),)*2) for S in spins(2*w)}
        for S in s.rho:
            for Sp,ix in groups(n,S,2*w): s.rw[Sp]+=s.rho[S][np.ix_(ix,ix)]
        s.VV={}
        for S in s.Ss: e,V=np.linalg.eigh(s.rw[S]); ke=e>cut; s.VV[S]=V[:,ke]/np.sqrt(e[ke])
        s.shapes=[(p,S,len(paths(2*w-2,S)),s.VV[S].shape[1]) for p in s.al for S in s.Ss]; s.size=sum(a*b for _,_,a,b in s.shapes); s.g={}
        for S in s.Sr:
            G0={};G2={}
            for Sp,ix in groups(n,S,2*w): G0.setdefault(Sp,[]).append(ix)
            for Sp,ix in groups(n-2,S,2*w-2): G2.setdefault(Sp,[]).append(ix)
            s.g[S]=(G0,G2)
        s.D={}
        s.bonds=[(2*x,2*x+1,tp,Jp) for x in range(k)]+[(2*x+l,2*x+2+l,tl,Jl) for x in range(k-1) for l in (0,1)]
        s.R0={S:word(n,S,list(range(n-1))*2,np.eye(len(paths(n,S)))).astype(F) for S in s.Sr}; s.R2={S:word(n-2,S,list(range(n-3))*2,np.eye(len(paths(n-2,S)))).astype(F) for S in s.Sr}
    def toB(s,z):
        B={};o=0
        for p,S,a,b in s.shapes: B[(p,S)]=z[o:o+a*b].reshape(a,b)@s.VV[S].T; o+=a*b
        return B
    def lift(s,B,a,S,dt=F):
        n=2*s.k; G0,G2=s.g[S]; out={}
        for p in s.al:
            T=np.zeros((len(paths(n-2,S)),len(paths(n,S))),dt)
            for Sp in s.Ss:
                if Sp in G0 and Sp in G2 and (p,Sp) in B:
                    for ix,jx in zip(G0[Sp],G2[Sp]): T[np.ix_(jx,ix)]+=B[(p,Sp)].astype(dt)
            if a:
                if dt==F: T=s.R2[S].T@T@s.R0[S]
                else: w0=list(range(n-1))[::-1]*2; w2=list(range(n-3))[::-1]*2; T=word(n,S,w0,word(n-2,S,w2,T).T).T
            out[(p[0]+2*a,p[1]+2*a)]=T
        return out
    def Dp(s,S,p):
        if (S,p) not in s.D:
            m=2*s.k-2; f=len(paths(m,S)); I=np.eye(f); D=np.zeros((f,f))
            for a,b,t,J in s.bonds:
                if a not in p and b not in p: D+=J*(swap(m,S,pos2(p,a),pos2(p,b))-I)/2
            s.D[(S,p)]=D.astype(F)
        return s.D[(S,p)]
    def hL(s,S,p,L,dt=F):   # (H L)[p]
        m=2*s.k-2; y=np.zeros((len(paths(m,S)),len(paths(m+2,S))),dt)
        if p in L: y+=s.Dp(S,p).astype(dt)@L[p] if dt==F else sum(J/2*(word(m,S,(lambda i,j:list(range(i,j))+list(range(i,j))[-2::-1])(pos2(p,a),pos2(p,b)),L[p])-L[p]) for a,b,t,J in s.bonds if a not in p and b not in p)
        for a,b,t,J in s.bonds:
            if t==0 or (a in p)==(b in p): continue
            h,o=(a,b) if a in p else (b,a); q=tuple(sorted([z for z in p if z!=h]+[o]))
            if q in L: P1,P2=pos2(q,h),pos2(p,o); y+=(-t*(-1)**abs(P1-P2))*word(m,S,range(P1,P2) if P1<P2 else range(P1-1,P2-1,-1),L[q])
        return y
    def adj(s,a,S,q,Y,g):
        p=(q[0]-2*a,q[1]-2*a); G0,G2=s.g[S]; M=s.R2[S]@Y@s.R0[S].T if a else Y
        for Sp in s.Ss:
            if Sp in G0 and Sp in G2:
                for ix,jx in zip(G0[Sp],G2[Sp]): g[(p,Sp)]+=M[np.ix_(jx,ix)]
    def app(s,z):
        w=s.w; B=s.toB(z); gK={(p,S):np.zeros((len(paths(2*w-2,S)),len(paths(2*w,S)))) for p in s.al for S in s.Ss}; gG={q:v.copy() for q,v in gK.items()}; s1={(p[0]+2,p[1]+2) for p in s.al}; s0=set(s.al)
        for S in s.Sr:
            r=s.rho[S].astype(F); Hr=(s.H[S]@s.rho[S]).astype(F); rH=Hr.T
            L=s.lift(B,1,S)
            for p in s1|s0:
                h=s.hL(S,p,L)@r; l=L.get(p); A=h-(l@Hr if l is not None else 0)
                if p in s1: s.adj(1,S,p,A/2+(h-l@rH)/2,gK); s.adj(1,S,p,l@r,gG)
                if p in s0:
                    s.adj(0,S,p,A,gK)
                    if l is not None: s.adj(0,S,p,l@r,gG)
            L=s.lift(B,0,S)
            for p in s1:
                l=L.get(p); s.adj(1,S,p,s.hL(S,p,L)@r-(l@rH if l is not None else 0),gK)
                if l is not None: s.adj(1,S,p,l@r,gG)
        f=lambda g: np.concatenate([(g[(p,S)]@s.VV[S]).ravel() for p,S,_,_ in s.shapes]); return f(gK),f(gG)
    def sy(s,z):
        B=symmetrize(s.w,s.toB(z)); return np.concatenate([(B.get((p,S),np.zeros((len(paths(2*s.w-2,S)),len(paths(2*s.w,S)))))@s.rw[S]@s.VV[S]).ravel() for p,S,_,_ in s.shapes])
    def run(s,z=None,tol=1e-3,maxit=60,log=True):
        t=time.time(); z=s.sy(np.random.default_rng(1).normal(size=s.size)) if z is None else z; Q=[];KQ=[];GQ=[]
        for it in range(maxit):
            for _ in range(2):
                for q in Q: z=z-q*(q@z)
            nz=np.linalg.norm(z)
            if nz<1e-7: break
            z=z/nz; kz,gz=s.app(z); Q.append(z);KQ.append(kz);GQ.append(gz); A=np.array(Q); K=A@np.array(KQ).T; G=A@np.array(GQ).T; K=(K+K.T)/2;G=(G+G.T)/2
            ss,U=np.linalg.eigh(G); ke=ss>1e-6*ss[-1]; T=U[:,ke]/np.sqrt(ss[ke]); ee,Z=np.linalg.eigh(T.T@K@T); y=T@Z[:,0]; e=ee[0]; res=np.array(KQ).T@y-e*(np.array(GQ).T@y); x=A.T@y; rn=np.linalg.norm(res); del A
            if log and it%8==0: print("   it",it,"e %.5f res %.1e  %.0fs rss %.0f MB"%(e,rn,time.time()-t,rss()),flush=True)
            if rn<tol: break
            if len(Q)>=30: Q=[x/np.linalg.norm(x)]; kz,gz=s.app(Q[0]); KQ=[kz];GQ=[gz]
            z=s.sy(res)
        return e,symmetrize(s.w,s.toB(x)),rn
    def KD(s,B):
        """N,D averaged over leg exchange and mirror, double precision"""
        N={S:np.zeros((s.R.f[S],)*2) for S in s.R.Ss}; D={S:v.copy() for S,v in N.items()}
        for S in s.Sr:
            L1=s.lift(B,1,S,float); L0=s.lift(B,0,S,float)
            for p in set(L1)|set(L0):
                X=(L1[p] if p in L1 else 0)+(2*L0[p] if p in L0 else 0); y=s.hL(S,p,L1,float)
                if p in L1: y-=L1[p]@s.H[S]; D[S]+=X.T@L1[p]
                N[S]+=X.T@y
            N[S]=(N[S]+N[S].T)/2; D[S]=(D[S]+D[S].T)/2
        return reflK(s.k,N),reflK(s.k,D)
def c2find(s,B,e,ehat,lams,log=True):
    N,D=s.KD(B); M=s.R.mat(s.x0); dd=sum((M[S]*(D[S]@M[S])).sum() for S in s.R.Ss); nn=sum((M[S]*(N[S]@M[S])).sum() for S in s.R.Ss); print("ring value",nn/dd,"eps",s.k*ehat-s.e0/2,"norm N",max(np.abs(np.linalg.eigvalsh(N[S])).max() for S in N),flush=True); best=(9,0)
    for l in lams:
        c=nn/dd+.01; x=s.x0
        for _ in range(5):
            mu,x,_r=low2(s.R,{S:s.H[S]-l*(N[S]-c*D[S]) for S in s.R.Ss},x=x,tol=1e-5); g=(s.k*ehat-mu/2)/l; c+=min(max(g/dd,-.2),.2)
            if abs(g)<5e-5: break
        print("   lam",l,"c2 %.5f g %.1e"%(c,g),flush=True)
        if g<2e-4 and c<best[0]: best=(c+2e-4,l)
    return best,N,D
if __name__=="__main__":
    a=sys.argv; w=int(a[1]); P=list(map(float,a[2:6])); ehat=float(a[6]); t=time.time(); s=Big(w,P,cut=float(a[7])); print("size",s.size,"pairs",len(s.al),"ring E0/L",s.e0/(2*s.k),"%.0fs rss %.0f MB"%(time.time()-t,rss()),flush=True)
    e,B,rn=s.run(maxit=int(a[8])); pickle.dump((P,B,e),open(a[9],"wb")); s.D={}; (c,l),N,D=c2find(s,B,e,ehat,[float(x) for x in a[10].split(",")]); print("RESULT w",w,P,"trial %.5f res %.1e c2 %.5f lam %g  %.0fs rss %.0f MB"%(e,rn,c,l,time.time()-t,rss()))

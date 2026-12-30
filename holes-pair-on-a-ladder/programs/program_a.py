"""PROGRAM A. Interval arithmetic (Arb, 100 bits) in the basis of coupling paths (Young's orthogonal form of the permutations). Written separately from program B:
no floating-point error estimates. (Program B's basis and formulas are not used; both programs take a floating-point guess for check C1 from the files su2lib, pair, ring, cone.) A matrix Z is accepted as positive definite only if an interval product T^t Z T is closer to 1 than 1 in the row-sum norm."""
import sys,time
import numpy as np
from flint import arb,arb_mat,ctx
from cert_io import load
ctx.prec=100
Zero,One=arb(0),arb(1)
def A_(x): return arb(float(x))                      # the certificate consists of binary fractions, taken literally
def dec(x): return arb(str(x))                       # couplings are decimal numbers
class Basis:
    """paths s_1..s_n (doubled spins) ending in S, sorted; steps +-1 from 0, never negative"""
    store={}
    def __new__(c,n,S):
        if (n,S) in c.store: return c.store[(n,S)]
        o=object.__new__(c); c.store[(n,S)]=o; o.n,o.S=n,S; P=[()]
        for i in range(n): P=[p+(q,) for p in P for q in ((p[-1] if p else 0)-1,(p[-1] if p else 0)+1) if q>=0 and abs(q-S)<=n-1-i]
        o.P=sorted(p for p in P if (p[-1] if p else 0)==S); o.f=len(o.P); o.ix={p:i for i,p in enumerate(o.P)}; o.adj=[o._adj(i) for i in range(n-1)]; return o
    def _adj(o,i):
        d=np.empty(o.f,object); c=np.empty(o.f,object); t=np.arange(o.f)
        for k,p in enumerate(o.P):
            a=p[i-1] if i else 0; e=p[i+1]; c[k]=Zero
            if a!=e: d[k]=One; continue
            r=One/(a+1); d[k]=-r if p[i]==a+1 else r
            if a>0: t[k]=o.ix[p[:i]+(2*a-p[i],)+p[i+1:]]; c[k]=(One-r*r).sqrt()
        return d,c,t
    def left(o,i,M): d,c,t=o.adj[i]; return d[:,None]*M+c[:,None]*M[t]     # (transposition i,i+1) M
    def word(o,w,M):
        for i in w: M=o.left(i,M)
        return M
    def eye(o): M=np.full((o.f,o.f),Zero,object); M[np.arange(o.f),np.arange(o.f)]=One; return M
    def conj(o,w,M):   # P M P^t with P = product of the transpositions of the word, first letter first
        return o.word(w,o.word(w,M).T).T
def move(p,q): return list(range(p,q)) if p<q else list(range(p-1,q-1,-1))     # spin at place p goes to place q
def trans(i,j): w=list(range(i,j)); return w+w[-2::-1]                           # exchange of the spins i<j
def sortword(g):   # permutation place -> place g as a word
    cur=list(g);w=[]
    for a in range(len(cur)):
        for b in range(len(cur)-1-a):
            if cur[b]>cur[b+1]: cur[b],cur[b+1]=cur[b+1],cur[b]; w.append(b)
    return w
def mat(M): return arb_mat(M.shape[0],M.shape[1],M.ravel().tolist())
def obj(M): return np.array(M.entries(),dtype=object).reshape(M.nrows(),M.ncols())
def prod(*L):
    r=mat(L[0])
    for x in L[1:]: r=r*mat(x)
    return obj(r)
def cert(X): return np.array([[A_(v) for v in r] for r in np.asarray(X)],dtype=object).reshape(np.shape(X))
def pd(Z):
    n=Z.shape[0]; F=np.array([[float(v.mid()) for v in r] for r in Z]); F=(F+F.T)/2
    try: L=np.linalg.cholesky(F)
    except np.linalg.LinAlgError: return False
    T=mat(cert(np.linalg.inv(L).T)); Zs=mat((Z+Z.T)/2); G=obj(T.transpose()*Zs*T); worst=Zero
    for i in range(n):
        s=Zero
        for j in range(n): s+=abs(G[i,j]-(1 if i==j else 0))
        if not s<1: return False
    return True
def spins(n): return range(n%2,n+1,2)
def pre(n,S,m):   # suffix classes: list of (S', indices with prefix running through Basis(m,S'))
    b=Basis(n,S); d={}
    for p in b.P: d[(p[m-1] if m else 0,p[m:])]=1
    return [(q,np.array([b.ix[r+suf] for r in Basis(m,q).P])) for q,suf in sorted(d)]
def exchange(b,pairs):   # sum c (P_ij - 1)/2
    M=np.full((b.f,b.f),Zero,object); I=b.eye()
    for i,j,c in pairs: M=M+(b.word(trans(i,j),I)-I)*(c/2)
    return M
def ladder(k,Jl,Jp): return [(2*x,2*x+1,Jp) for x in range(k)]+[(2*x+l,2*x+2+l,Jl) for x in range(k-1) for l in (0,1)]
def cutmap(n,W,S,i):
    """completely positive map belonging to S_i . S_i' (with minus sign), W[S] blocks of n spins"""
    b=Basis(n,S); w=move(i,n-1); Wp=lambda q: Basis(n,q).conj(w,W[q])
    cls={q:ix for q,ix in pre(n,S,n-1)}; g=np.empty(b.f,object)
    for q,ix in cls.items(): g[ix]=(arb(S+2)/(4*S)).sqrt() if q==S-1 else -(arb(S)/(4*(S+2))).sqrt()
    out=g[:,None]*Wp(S)*g[None,:]
    for So in (S-2,S+2):
        a=(S+So)//2
        if So in W and a in cls and a>0:
            jo={q:ix for q,ix in pre(n,So,n-1)}[a]; r=One/(a+1); out[np.ix_(cls[a],cls[a])]+=Wp(So)[np.ix_(jo,jo)]*((One-r*r).sqrt()/2)
    return b.conj(w[::-1],out)
def cone(n,Af,W,sites,mu,Jl):
    """n spins per block"""
    ok=True
    for S in spins(n):
        X=prod(Af[S],W[S]); Z=X+X.T-W[S]*mu
        for i in sites: Z=Z-(cutmap(n,W,S,i)+W[S]/4)*Jl
        ok&=pd(Z) and pd(W[S])
    return ok
def ehat(Jl,Jp,j):
    """(E_open(2j)-E_open(2j-2))/2 : upper bound by a trial state, lower bound by the cone; guesses from floating point"""
    from ring import Ring; from pair import Hwin0; from cone import refine,flip; R=[]; val=[]
    fl=(float(Jl.mid()),float(Jp.mid()))
    for n1 in (j,j-1):
        r=Ring(n1,fl[0]); r.Pi=r.Pi[2:]; H={S:Hwin0(n1,S,*fl) for S in r.Ss}; e,x=r.low(H); e,x,_=refine(r,H,x); M=flip(r,r.mat(x)); s=np.sign(np.trace(M[0])); W={}
        for S in r.Ss: W[S]=s*(M[S]+M[S].T)/2+(1e-9*np.sqrt(S+1.0)*np.eye(r.f[S]) if n1==j-1 else 0)
        Wa={S:cert(W[S]) for S in W}; Af={S:exchange(Basis(2*n1,S),ladder(n1,Jl,Jp)) for S in W}
        if n1==j:
            nu=Zero;de=Zero
            for S in W:
                Z=prod(Af[S],Wa[S])*2
                for i in (2*n1-2,2*n1-1): Z=Z-(cutmap(2*n1,Wa,S,i)+Wa[S]/4)*Jl
                nu+=sum((Z*Wa[S]).ravel().tolist(),Zero); de+=sum((Wa[S]*Wa[S]).ravel().tolist(),Zero)
            val.append(nu/de)
        else:
            mu=A_(e-1e-7)
            if not cone(2*n1,Af,Wa,(2*n1-2,2*n1-1),mu,Jl): print('RESULT A FAIL: ehat'); sys.exit(1)
            val.append(mu)
    return (val[0]-val[1])/2
def lam_ok(C): return C["lam"]>0 and C["k"]>=2 and C["w"]>=2
def window(k,Y,X1,P,cT):
    tl,tp,Jl,Jp=P; n=2*k-1; ok=True; nb=2*k-2; ref=[2*(k-2-x//2)+x%2 for x in range(nb)]; YL={S:Basis(nb,S).conj(sortword(ref),Y[S]) for S in Y}
    pos=lambda j,x,l: 2*x+l-(1 if (x>j or (x==j and l==1)) else 0)
    for S in spins(n):
        b=Basis(n,S); f=b.f; N=k*f; I=b.eye(); H=np.full((N,N),Zero,object); D=np.full((N,N),Zero,object); U=np.full((N,N),Zero,object); bl=lambda j: slice(j*f,(j+1)*f)
        for j in range(k):
            H[bl(j),bl(j)]=exchange(b,[tuple(sorted((pos(j,j,1),pos(j,y,1))))+(Jl/(k-1),) for y in (j-1,j+1) if 0<=y<k]); T=I
            for y in range(k):
                if y!=j: T=-b.word([pos(j,y,0)],T)
            D[bl(j),bl(j)]=T*(-tp/k)
            if j+1<k: C=b.word([2*j],I)*(tl/(k-1)); H[bl(j+1),bl(j)]=C; H[bl(j),bl(j+1)]=C.T
            U[bl((j-1)%k),bl(j)]=b.word(move(0,n-1)*(1 if j==0 else 2),I)
        E=np.full((N,N),Zero,object); Bm=E.copy(); L=E.copy(); Rr=E.copy(); o=(k-1)*f
        for q,ix in pre(n,S,n-2):
            kx=np.concatenate([j*f+ix for j in range(k-1)]); E[np.ix_(kx,kx)]+=X1[0][q]
            if len(X1)>1: Bm[np.ix_(kx,kx)]+=X1[1][q]
        for q,ix in pre(n,S,n-1): L[np.ix_(o+ix,o+ix)]+=YL[q]; Rr[np.ix_(o+ix,o+ix)]+=Y[q]
        if len(X1)>1:
            last=-b.word([n-2],I); PL=np.full((N,N),Zero,object)
            for j in range(k): PL[bl(j),bl(j)]=last
            Bm=prod(Bm,PL); Bm=(Bm+Bm.T)/2
        for e in ((1,-1) if len(X1)>1 else (1,)):
            F=E+Bm*e; Z=H+D*e+L+F+prod(U.T,Rr-F,U); Z[np.arange(N),np.arange(N)]-=cT/k; ok&=pd(Z)
    return ok
def liftA(w,B,n,a,S):   # {pair: matrix} in the block S
    if S<=2*n-2:
        b0,b2=Basis(2*n,S),Basis(2*n-2,S); d={}; g0={}; g2={}
        for q,ix in pre(2*n,S,2*w): g0.setdefault(q,[]).append(ix)
        for q,ix in pre(2*n-2,S,2*w-2): g2.setdefault(q,[]).append(ix)
        for (p,q),M in B.items():
            if q in g0 and q in g2:
                T=d.setdefault((p[0]+2*a,p[1]+2*a),np.full((b2.f,b0.f),Zero,object))
                for i0,i2 in zip(g0[q],g2[q]): T[np.ix_(i2,i0)]+=M
        # bring the 2a leading spins from the back to the front on both sides
        w0=(move(2*n-1,0))*(2*a); w2=(move(2*n-3,0))*(2*a)
        return {p:b0.word(w0,b2.word(w2,d.pop(p)).T).T for p in list(d)}
    return {}
def pairK(w,B,P,c2):
    tl,tp,Jl,Jp=P; n=w+2; pos=lambda p,s:s-(s>p[0])-(s>p[1]); K={}
    bonds=[(2*x,2*x+1,tp,Jp) for x in range(n)]+[(2*x+l,2*x+2+l,tl,Jl) for x in range(n-1) for l in (0,1)]
    for S in spins(2*n):
        b=Basis(2*n,S); K[S]=np.full((b.f,b.f),Zero,object)
        if S>2*n-2: continue
        L0=liftA(w,B,n,0,S); L1=liftA(w,B,n,1,S)
        b2=Basis(2*n-2,S); H0=mat(exchange(b,ladder(n,Jl,Jp)))
        for r in sorted(set(L0)|set(L1)):      # y = (H B_1 - B_1 H - c2 B_1) at the hole pair r
            y=np.full((b2.f,b.f),Zero,object)
            if r in L1: y=y+prod(exchange(b2,[(pos(r,i),pos(r,j),J) for i,j,_,J in bonds if i not in r and j not in r]),L1[r])-obj(mat(L1[r])*H0)-L1[r]*c2
            for i,j,t,_ in bonds:
                if (i in r)==(j in r): continue
                e,h=(i,j) if i in r else (j,i)            # before the hop the electron sits on e (a hole in r) and the hole on h
                q=tuple(sorted([z for z in r if z!=e]+[h]))
                if q in L1: p1,p2=pos(q,e),pos(r,h); y=y+b2.word(move(p1,p2),L1[q])*(-t*(-1)**abs(p1-p2))
            X=(L1[r] if r in L1 else 0)+(L0[r]*2 if r in L0 else 0); K[S]=K[S]+prod(X.T,y)
        M=K[S]; M=(M+M.T)/2
        for g in ([x^1 for x in range(2*n)],[2*(n-1-x//2)+x%2 for x in range(2*n)]): M=(M+b.conj(sortword(g),M))/2
        K[S]=M
    return K
if __name__=="__main__":
    t=time.time(); C=load(sys.argv[1]); P=tuple(dec(x) for x in C["P"]); tl,tp,Jl,Jp=P; k,n1,w=C["k"],C["n1"],C["w"]; eh=A_(C["ehat"]); ev=ehat(Jl,Jp,C.get("jhat",4)); ok=bool(ev<eh); print("ehat proven <=",ev.str(12),"used",C["ehat"],ok,flush=True)
    Y={}
    for S in spins(2*k-2): M=cert(C["Y"][S]); M=(M+M.T)/2; Y[S]=M
    X1=[{S:(lambda M:(M+M.T)/2)(cert(x[S])) for S in x} for x in C["X1"]]; cT,mo=A_(C["cT"]),A_(C["muo"]); r1=window(k,Y,X1,P,cT); print("windows with one hole:",r1,"%.0fs"%(time.time()-t),flush=True)
    Af={}
    for S in spins(2*n1):
        Af[S]=exchange(Basis(2*n1,S),ladder(n1,Jl,Jp))
        for q,ix in pre(2*n1,S,2*k-2): Af[S][np.ix_(ix,ix)]-=Y[q]
    sy=lambda W:{S:(lambda M:(M+M.T)/2)(cert(W[S])) for S in W}
    r2=cone(2*n1,Af,sy(C["Wo"]),(2*n1-2,2*n1-1),mo,Jl) and n1>=k-1; lo=cT+mo-(2*n1+1)*eh; print("open segment:",r2,"E(1)-E(0) >=",lo.str(12),"%.0fs"%(time.time()-t),flush=True)
    n=w+2; c2=A_(C["c2"]); B={key:cert(v) for key,v in C["B"].items()}
    for (p,S) in B:   # hypothesis of (5.1): the two rung numbers add up to w-2, w-1 or w; pairs of different sites inside the w rungs
        if not (0<=p[0]<p[1]<2*w and w-2<=p[0]//2+p[1]//2<=w): print("RESULT A FAIL: forbidden pair of holes",p); sys.exit(1)
    if n1<k-1 or not lam_ok(C): print("RESULT A FAIL: hypotheses"); sys.exit(1)
    K=pairK(w,B,P,c2); lam=A_(C["lam"]); Ap={S:exchange(Basis(2*n,S),ladder(n,Jl,Jp))-K[S]*lam for S in spins(2*n)}; print("K built %.0fs"%(time.time()-t),flush=True)
    r3=cone(2*n,Ap,sy(C["W"]),(0,1,2*n-2,2*n-1),2*n*eh+arb("1e-13"),Jl); ok=ok and r1 and r2 and r3; print("pair:",r3,"E(2)-E(0) <=",C["c2"],flush=True); D=2*lo-c2
    print("RESULT A",C["P"],"2E(1)-E(0)-E(2) >=",D.str(12),"PASS" if ok else "FAIL","%.0fs"%(time.time()-t))

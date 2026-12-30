"""PROGRAM B. args: certificate file. All inequalities checked in the ordinary basis (hole sites, spins up/down), sector by sector in S_z, with bounds for the rounding errors.
The input matrices are only guesses: whatever they are, a passed check is a proof. No representation theory is used in the checks (only to unpack the guesses)."""
import numpy as np, itertools, math
from scipy.linalg import cholesky
from functools import lru_cache
import su2lib as Y
U=2.0**-53
def fro(A): return float(np.linalg.norm(A))*(1+1e-10)
def psd(M,err,what,verbose=True):
    """returns a proven lower bound of the least eigenvalue of every symmetric matrix within err (spectral norm) of M. Rump: if fl-Cholesky of M - s runs through, least eigenvalue >= s - n(n+3)u max|diag| style bound"""
    M=(M+M.T)/2; n=len(M); d=float(np.abs(np.diag(M)).max())+1
    w=np.linalg.eigvalsh(M)[0] if n<=1500 else None
    if w is None:
        from scipy.sparse.linalg import eigsh
        s0=float(np.abs(M).sum(1).max()); w=float(eigsh(lambda_op(M,s0),k=1,which='LA',tol=1e-9,return_eigenvectors=False)[0]); w=s0-w
    c=4*(n+3)*(n+3)*U*d       # generous version of gamma_{n+1} tr(M)
    s=w-2*c-1e-13*d
    A=M.copy(); A[np.diag_indices(n)]-=s
    cholesky(A,lower=False,overwrite_a=True,check_finite=True)   # raises if not positive
    return s-c-err
def lambda_op(M,s0):
    from scipy.sparse.linalg import LinearOperator
    return LinearOperator(M.shape,matvec=lambda x:s0*x-M@x,dtype=float)
# ---------- unpacking of the guesses
@lru_cache(None)
def cgvec(n,S,M):
    """matrix 2^n (sector) x f(n,S): highest-to-lowest weight vectors of the paths, sector M (doubled). index = bit pattern, spin i = bit i, 1 = up"""
    if n==0: return {():np.array([1.0])} if S==0 and M==0 else {}
    out={}; N=2**(n-1)
    for j in (S-1,S+1):
        if j<0 or j>n-1: continue
        a=(j+M+1)/2; b=(j-M+1)/2  # j+M+1/2, j-M+1/2 in ordinary units
        up=cgvec(n-1,j,M-1) if abs(M-1)<=j else {}; dn=cgvec(n-1,j,M+1) if abs(M+1)<=j else {}
        if S==j+1: cu,cd=math.sqrt(max(a,0)/(j+1)),math.sqrt(max(b,0)/(j+1))
        else: cu,cd=-math.sqrt(max(b,0)/(j+1)),math.sqrt(max(a,0)/(j+1))
        for p in Y.paths(n-1,j):
            v=np.zeros(2*N)
            if p in up: v[N:]+=cu*up[p]
            if p in dn: v[:N]+=cd*dn[p]
            out[p+(S,)]=v
    return out
@lru_cache(None)
def sec(n,M): return np.array([m for m in range(2**n) if 2*bin(m).count('1')-n==M])
@lru_cache(None)
def cgmat(n,S,M):
    d=cgvec(n,S,M); P=Y.paths(n,S); return np.array([d[p][sec(n,M)] for p in P]).T
def tofull(n,X,M):  # sum over S of X_S in sector M
    out=0
    for S in X:
        if S>=abs(M): C=cgmat(n,S,M); out=out+C@X[S]@C.T
    return out
def permsec(n,M,g):
    """matrix action on basis states: spin at place i goes to place g[i]; returns index map"""
    s=sec(n,M); t=np.zeros_like(s)
    for i in range(n): t|=((s>>i)&1)<<g[i]
    return np.searchsorted(s,t)
def exch(n,M,i,j):  # (P_ij - 1)/2 as (diag, map)
    s=sec(n,M); b=((s>>i)&1)!=((s>>j)&1); t=np.where(b,s^((1<<i)|(1<<j)),s); return b,np.searchsorted(s,t)
def addex(H,n,M,i,j,J):
    b,t=exch(n,M,i,j); k=np.nonzero(b)[0]; H[k,k]-=J/2; H[k,t[k]]+=J/2
def h_open(k,M,Jl,Jp,wr=1.0,wl=1.0):
    n=2*k; H=np.zeros((len(sec(n,M)),)*2)
    for x in range(k): addex(H,n,M,2*x,2*x+1,Jp*wr)
    for x in range(k-1):
        for l in (0,1): addex(H,n,M,2*x+l,2*x+2+l,Jl*wl)
    return H
def emb_first(X,m,n,M):
    """X (dict sector -> matrix on m spins) on the first m (low bits) of n spins"""
    s=sec(n,M); lo=s&((1<<m)-1); hi=s>>m; out=np.zeros((len(s),)*2)
    for h in np.unique(hi):
        ix=np.nonzero(hi==h)[0]; Mm=M-(2*bin(int(h)).count('1')-(n-m)); j=np.searchsorted(sec(m,Mm),lo[ix]); out[np.ix_(ix,ix)]=X[Mm][np.ix_(j,j)]
    return out
def emb_last(X,m,n,M):
    s=sec(n,M); lo=s&((1<<(n-m))-1); hi=s>>(n-m); out=np.zeros((len(s),)*2)
    for l in np.unique(lo):
        ix=np.nonzero(lo==l)[0]; Mm=M-(2*bin(int(l)).count('1')-(n-m)); j=np.searchsorted(sec(m,Mm),hi[ix]); out[np.ix_(ix,ix)]=X[Mm][np.ix_(j,j)]
    return out
def sectors(n): return [M for M in range(-n,n+1,2)]
def fullop(n,X):  # exact symmetric and spin-flip symmetric float matrices in all sectors
    out={}
    for M in sectors(n):
        if M<0: continue
        F=tofull(n,X,M); F=(F+F.T)/2
        if M==0: F=(F+F[::-1,::-1])/2
        out[M]=F; out[-M]=F[::-1,::-1].copy()
    return out
import sys,time
from cert_io import load
def ehat_b2(Jl,Jp,j):
    """same with 2j and 2j-2 rungs: trial state in block form, lower bound by the cone"""
    from ring import Ring; from pair import Hwin0; from cone import refine,flip; val=[]
    for n1 in (j,j-1):
        R=Ring(n1,Jl); R.Pi=R.Pi[2:]; H={S:Hwin0(n1,S,Jl,Jp) for S in R.Ss}; e,x=R.low(H); e,x,_=refine(R,H,x); M=flip(R,R.mat(x)); s=np.sign(np.trace(M[0])); N=2*n1
        W={S:s*(M[S]+M[S].T)/2+(1e-9*np.sqrt(S+1.0)*np.eye(R.f[S]) if n1==j-1 else 0) for S in R.Ss}; Wf=unpackW(N,W); Af={m:h_open(n1,m,Jl,Jp) for m in sectors(N)}
        if n1==j-1:
            mu=e-1e-7; z,w=conecheck(n1,Af,{m:16*U*fro(Af[m]) for m in Af},(N-2,N-1),mu,Wf,Jl,False,"ehat cone"); val.append(mu)
            if not (z>=0 and w>0): print('RESULT B FAIL: ehat'); sys.exit(1)
        else:
            nu=de=er=0.0
            for m in sectors(N):
                w0=Wf[m]; Z=Af[m]@w0; Z=Z+Z.T; sm=sec(N,m)
                for i in (N-2,N-1): Z=Z-Jl*spinmap(N,m,i,Wf)
                nu+=float((Z*w0).sum()); de+=float((w0*w0).sum()); er+=20*(len(sm)+80)*U*(fro(Af[m])+8)*fro(w0)**2
            val.append(nu/de+er/de+1e-12)
    return (val[0]-val[1])/2,val[0],val[1]
def spinmap(N,M,i,Wf):
    s=sec(N,M); w0=Wf[M]; up=((s>>i)&1); sz=up-.5; T=np.outer(sz,sz)*w0+w0/4
    if M-2 in Wf: ix=np.nonzero(up==1)[0]; j=np.searchsorted(sec(N,M-2),s[ix]^(1<<i)); T[np.ix_(ix,ix)]+=.5*Wf[M-2][np.ix_(j,j)]
    if M+2 in Wf: ix=np.nonzero(up==0)[0]; j=np.searchsorted(sec(N,M+2),s[ix]|(1<<i)); T[np.ix_(ix,ix)]+=.5*Wf[M+2][np.ix_(j,j)]
    return T
def liftb(Bf,w,n,a,M):
    """{pair on n rungs: matrix sec(2n-2,M) x sec(2n,M)}; B on rungs a..a+w-1; Bf[p][Mm] matrices on 2w spins"""
    N=2*n; s=sec(N,M); la=2*a; lo=s&((1<<la)-1); mid=(s>>la)&((1<<2*w)-1); hi=s>>(la+2*w); t=sec(N-2,M); out={}
    for p in Bf:
        L=np.zeros((len(t),len(s)))
        for h in np.unique(hi):
            for l in np.unique(lo):
                ix=np.nonzero((hi==h)&(lo==l))[0]; Mm=M-(2*bin(int(h)).count('1')+2*bin(int(l)).count('1')-(N-2*w))
                if Mm not in Bf[p]: continue
                sm=sec(2*w-2,Mm); jx=np.searchsorted(t,(int(h)<<(la+2*w-2))|(sm<<la)|int(l)); L[np.ix_(jx,ix)]=Bf[p][Mm][:,np.searchsorted(sec(2*w,Mm),mid[ix])]
        out[(p[0]+la,p[1]+la)]=L
    return out
def ND_b(Bf,w,n,M,tl,tp,Jl,Jp):
    N=2*n; m=N-2; pos=lambda p,s:s-(s>p[0])-(s>p[1]); L0=liftb(Bf,w,n,0,M); L1=liftb(Bf,w,n,1,M); H0=h_open(n,M,Jl,Jp); f=len(sec(N,M)); Nn=np.zeros((f,f)); Dd=np.zeros((f,f)); size=0
    bonds=[(2*x,2*x+1,tp,Jp) for x in range(n)]+[(2*x+l,2*x+2+l,tl,Jl) for x in range(n-1) for l in (0,1)]
    for p in sorted(set(L0)|set(L1)):
        X=(L1[p] if p in L1 else 0)+(2*L0[p] if p in L0 else 0); y=np.zeros((len(sec(m,M)),f))    # X^T (H L1 - L1 H0)
        if p in L1:
            for a,b,t,J in bonds:
                if a not in p and b not in p: bb,mp=exch(m,M,pos(p,a),pos(p,b)); y+=J/2*(L1[p][mp]-L1[p])*bb[:,None]
            y-=L1[p]@H0; Dd+=X.T@L1[p]
        for a,b,t,J in bonds:   # from q to p by one electron hop: in p the hole sits on one end, in q on the other
            if t==0 or (a in p)==(b in p): continue
            to_hole,other=(a,b) if a in p else (b,a); q=tuple(sorted([z for z in p if z!=to_hole]+[other]))   # in q the electron is on to_hole and jumps to 'other'
            if q not in L1: continue
            P1,P2=pos(q,to_hole),pos(p,other); g=list(range(m)); z=list(range(m)); z.pop(P1); z.insert(P2,P1)   # z[new]=old
            for new,old in enumerate(z): g[old]=new
            mp=permsec(m,M,g); y2=np.zeros_like(y); y2[mp]=L1[q]; y+=-t*(-1)**abs(P1-P2)*y2
        Nn+=X.T@y; size+=fro(X)*(fro(y)+(fro(L1[p])*fro(H0) if p in L1 else 0))
    err=4*(max(len(sec(m,M)),f)+80)*U*size
    return (Nn+Nn.T)/2,(Dd+Dd.T)/2,err
def conecheck(n,Af,Aerr,sites,mu,Wf,Jl,log=True,name="cone"):
    """Af[M], Wf[M]: sectors of the block of n rungs (2n spins). checks W>0 and A W + W A - Jl sum_{i in sites}(S_i W S_i + W/4) - mu W >= 0.
    Then every energy of (block A)+(mirror block A)+ Jl sum_{i in sites}(S_i.S_i' - 1/4) is >= mu."""
    N=2*n; worst=9e9; wmin=9e9
    for M in sectors(N):
        A=Af[M]; w0=Wf[M]; Z=A@w0; Z=Z+Z.T-mu*w0; s=sec(N,M)
        for i in sites:
            up=((s>>i)&1); sz=up-.5; T=np.outer(sz,sz)*w0+w0/4
            if M-2 in Wf:
                ix=np.nonzero(up==1)[0]; j=np.searchsorted(sec(N,M-2),s[ix]^(1<<i)); T[np.ix_(ix,ix)]+=.5*Wf[M-2][np.ix_(j,j)]
            if M+2 in Wf:
                ix=np.nonzero(up==0)[0]; j=np.searchsorted(sec(N,M+2),s[ix]|(1<<i)); T[np.ix_(ix,ix)]+=.5*Wf[M+2][np.ix_(j,j)]
            Z=Z-Jl*T
        e=2*Aerr[M]*float(np.linalg.norm(w0,2)*(1+1e-9))+4*(len(s)+80)*U*(fro(A)+abs(mu)+8)*(fro(w0)+max([fro(Wf[q]) for q in (M-2,M+2) if q in Wf]+[0]))
        z=psd(Z,e,name); wm=psd(w0,0,"W"); worst=min(worst,z); wmin=min(wmin,wm)
        if log and M>=0: print("   ",name,"sector 2Sz",M,"dim",len(s),"error bound %.1e"%e,"least eigenvalue >= %.3e"%z,"of W >= %.3e"%wm,flush=True)
    return worst,wmin
def unpackW(N,W): return fullop(N,{S:W[S]/math.sqrt(S+1) for S in W})
def paircheck(P,B,w,ehat,lam,c2,W,log=True):
    """E(2)-E(0) <= c2"""
    tl,tp,Jl,Jp=P; n=w+2; N=2*n; mu=2*n*ehat+1e-12; keys=sorted(set(p for p,S in B)); Bf={}
    for p in keys:
        Bf[p]={M:sum(cgmat(2*w-2,S,M)@B[(p,S)]@cgmat(2*w,S,M).T for S in Y.spins(2*w-2) if S>=abs(M) and (p,S) in B) for M in sectors(2*w-2)}
    leg=[x^1 for x in range(N)]; ref=[2*(n-1-x//2)+x%2 for x in range(N)]; Af={};Ae={}
    for M in sectors(N):
        if abs(M)<=N-2: Nn,Dd,err=ND_b(Bf,w,n,M,tl,tp,Jl,Jp)
        else: Nn=np.zeros((1,1));Dd=Nn;err=0
        K=Nn-c2*Dd
        for g in (leg,ref): mp=permsec(N,M,g); K=(K+K[np.ix_(mp,mp)])/2
        Af[M]=h_open(n,M,Jl,Jp)-lam*K; Ae[M]=lam*err*(1+abs(c2))+8*U*fro(Af[M])
    return conecheck(n,Af,Ae,(0,1,N-2,N-1),mu,unpackW(N,W),Jl,log,"pair cone")
def openseg(n1,b,Yf,Jl,Jp):
    """block of n1 rungs, rung 0 = outer end next to the hole: A = H_open - Y^R on rungs 0..b-1"""
    Af={};Ae={}
    for M in sectors(2*n1): H=h_open(n1,M,Jl,Jp); E=emb_first(Yf,2*b,2*n1,M); Af[M]=H-E; Ae[M]=16*U*(fro(H)+fro(E))
    return Af,Ae
def opencheck(n1,b,Yf,Jl,Jp,mu,W,log=True):
    Af,Ae=openseg(n1,b,Yf,Jl,Jp); return conecheck(n1,Af,Ae,(2*n1-2,2*n1-1),mu,unpackW(2*n1,W),Jl,log,"open cone")
def windowcheck(k,Yf,X1,P,cT,log=True):
    """all states of k rungs with exactly one hole: hops/(k-1), rung hop/k, exchange of the electron beside the hole with its leg neighbours/(k-1), Y^R if the hole is on rung 0, Y^L if on rung k-1, X1 - tau X1; >= cT/k"""
    tl,tp,Jl,Jp=P; n=2*k-1; m=n-2; ns=2*k; pos=lambda p,s:s-(s>p); worst=9e9; km=k-1; nb=2*km
    ref=[2*(km-1-x//2)+x%2 for x in range(nb)]; YL={}
    for M in Yf: mp=permsec(nb,M,ref); YL[M]=Yf[M][np.ix_(mp,mp)]
    XA=X1[0]; XD=X1[1] if len(X1)>1 else None
    def x1full(M):
        out=[[None]*(2*km) for _ in range(2*km)]; C={S:cgmat(m,S,M) for S in XA if S>=abs(M)}
        def qmap(i):
            g=[0]*m
            for s in range(2*km):
                if s!=2*i: g[pos(2*i,s)]=pos(2*i+1,s^1)
            return permsec(m,M,g)
        q=[qmap(i) for i in range(km)]; inv=[np.argsort(x) for x in q]; sg=(-1)**(km-1)
        for j in range(km):
            for i in range(km):
                a=0;d=0
                for S in C:
                    f=C[S].shape[1]; a=a+C[S]@XA[S][j*f:(j+1)*f,i*f:(i+1)*f]@C[S].T
                    if XD is not None: d=d+C[S]@XD[S][j*f:(j+1)*f,i*f:(i+1)*f]@C[S].T
                if np.ndim(a)==0: continue
                out[2*j][2*i]=a; out[2*j+1][2*i+1]=a[np.ix_(inv[j],inv[i])]
                if XD is not None: out[2*j+1][2*i]=sg*d[inv[j],:]; out[2*j][2*i+1]=sg*d[:,inv[i]]
        return out
    for M in sectors(n):
        if M<0: continue      # everything is invariant under the flip of all spins
        N=len(sec(n,M)); T=np.zeros((ns*N,ns*N)); sl=lambda p:slice(p*N,(p+1)*N)
        for p in range(ns):
            D=np.zeros((N,N)); xr,o=p//2,p^1
            for y in (xr-1,xr+1):
                if 0<=y<k: addex(D,n,M,pos(p,o),pos(p,2*y+o%2),Jl/(k-1))
            T[sl(p),sl(p)]+=D
            for a,b,t in [(2*x,2*x+1,tp/k) for x in range(k)]+[(2*x+l,2*x+2+l,tl/(k-1)) for x in range(k-1) for l in (0,1)]:
                if t!=0 and p==b:
                    g=list(range(n))
                    for z in range(a+1,b): g[z]=z-1
                    g[a]=b-1; mp=permsec(n,M,g); Bm=np.zeros((N,N)); Bm[mp,np.arange(N)]=-t*(-1)**(b-1-a); T[sl(a),sl(b)]+=Bm; T[sl(b),sl(a)]+=Bm.T
        fr=fro(T); idx=sec(n,M)
        for l in (0,1):
            E=emb_first(YL,nb,n,M); T[sl(nb+l),sl(nb+l)]+=E; fr+=fro(E); E=emb_last(Yf,nb,n,M); T[sl(l),sl(l)]+=E; fr+=fro(E)
        for h in range(4):
            Mm=M-(2*bin(h).count('1')-2)
            if abs(Mm)>m: continue
            F=x1full(Mm); sm=sec(m,Mm); i1=np.searchsorted(idx,sm|(h<<m)); i2=np.searchsorted(idx,(sm<<2)|h)
            for p in range(2*km):
                for q in range(2*km):
                    if F[p][q] is None: continue
                    Bm=(F[p][q]+F[q][p].T)/2; fr+=2*fro(Bm); T[np.ix_(p*N+i1,q*N+i1)]+=Bm; T[np.ix_((p+2)*N+i2,(q+2)*N+i2)]-=Bm
        T[np.diag_indices(ns*N)]-=cT/k; w=psd(T,100*U*fr,"window"); worst=min(worst,w)
        if log: print("    window sector 2Sz",M,"dim",ns*N,"least eigenvalue >= %.3e"%w,flush=True)
    return worst
if __name__=="__main__":
    """args: certificate file. E1-part and E2-part of one parameter point"""
    t=time.time(); C=load(sys.argv[1]); P=C["P"]; eh=ehat_b2(P[2],P[3],C["jhat"]); ehat=C["ehat"]; ok=eh[0]<=ehat; print("point",P,"ehat proven %.9f used %.9f"%(eh[0],ehat),"ok" if ok else "FAIL",flush=True)
    Yf=fullop(2*C["k"]-2,C["Y"]); z1=windowcheck(C["k"],Yf,C["X1"],P,C["cT"]); z2,w2=opencheck(C["n1"],C["k"]-1,Yf,P[2],P[3],C["muo"],C["Wo"]); ok&=z1>=0 and z2>=0 and w2>0
    lo=C["cT"]+C["muo"]-(2*C["n1"]+1)*ehat; print("E(1)-E(0) >=",lo,"PASS" if ok else "FAIL","%.0fs"%(time.time()-t),flush=True)
    for (p,S) in C["B"]:   # hypothesis of (5.1)
        if not (0<=p[0]<p[1]<2*C["w"] and C["w"]-2<=p[0]//2+p[1]//2<=C["w"]): print("RESULT B FAIL: forbidden pair of holes",p); sys.exit(1)
    if C["n1"]<C["k"]-1 or not (C["lam"]>0 and C["k"]>=2): print("RESULT B FAIL: hypotheses"); sys.exit(1)
    z3,w3=paircheck(P,C["B"],C["w"],ehat,C["lam"],C["c2"],C["W"]); ok&=z3>0 and w3>0; print("E(2)-E(0) <=",C["c2"],"PASS" if ok else "FAIL")
    print("RESULT B",P,"2E(1)-E(0)-E(2) >= %.6f"%(2*lo-C["c2"]-1e-9),"PASS" if ok else "FAIL","%.0fs"%(time.time()-t))

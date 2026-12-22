"""Untrusted part for long waves: finds boxes and matrices F (floating point). Nothing in the proof depends on this file.
usage: python long_generate.py NAME K Amax n0 n1     searches a cover of 0 <= alpha^2 <= Amax, 0 <= alpha*Re <= K for n0 <= n <= n1 and writes
                                                     NAME.jsonl and NAME.npy into the current directory, in the format of certificates_long/
Unknowns c = (y, eta) as in Section 9; everything is polynomial in A = alpha^2 and affine in k = alpha*Re. F solves M*FK + K*FM = 2R at the centre of
the box, with R the positive part of (c D - T0), D = diag(delta_i^2), plus corrections for the corners; F decays fast in the index and is cut."""
import sys, os, json, warnings; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl
import long2
def nrm(m,j): return np.sqrt(2*(2*j+m+2.))
def B(m,b):
    j=np.arange(b); X=np.zeros((b,b)); X[j,j]=1/(2*np.sqrt((2*j+m+1.)*(2*j+m+2))); X[j[1:],j[:-1]]=-1/(2*np.sqrt((2*j[:-1]+m+2.)*(2*j[:-1]+m+3))); return X
def Rm(m,b):   # mult by r, z^m -> z^{m+1}
    j=np.arange(b); X=np.zeros((b,b)); X[j,j]=(j+m+1)/np.sqrt((2*j+m+1.)*(2*j+m+2)); X[j[:-1],j[1:]]=j[1:]/np.sqrt((2*j[1:]+m+1.)*(2*j[1:]+m)); return X
def Up(m,b):   # r e^m_j in e^{m+1}
    X=np.zeros((b,b)); th=lambda j:j/(2*j+m+1.)
    for j in range(b):
        X[j,j]=(1-th(j+1))*nrm(m+1,j)/nrm(m,j)
        if j: X[j-1,j]=th(j)*nrm(m+1,j-1)/nrm(m,j)
    return X
def Dn(m,b):   # r e^{m+1}_j in e^m
    X=np.zeros((b,b)); ph=lambda j:(j+1)/(2*j+m+2.)
    for j in range(b):
        X[j,j]=(1-ph(j))*nrm(m,j)/nrm(m+1,j)
        if j+1<b: X[j+1,j]=ph(j+1)*nrm(m,j+1)/nrm(m+1,j)
    return X
H=lambda X:X.conj().T
def padd(P,Q):
    n=max(len(P),len(Q)); return [(P[i] if i<len(P) else 0)+(Q[i] if i<len(Q) else 0) for i in range(n)]
def pmul(P,Q):
    R=[0]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q): R[i+j]=R[i+j]+x@y
    return R
def pH(P): return [H(x) for x in P]
def psc(P,s,sh=0): return [0*P[0]]*sh+[s*x for x in P]
CC={}
NG=1; SHEARF=1.
def pieces0(q,ex):
    b=q+ex; E=np.diag(np.ones(b-1),-1); w=E; u=1j*E.T@B(0,b)@E; zw,zu=B(0,b)@w,B(1,b)@u; c=lambda X:X[:q,:q]
    M=[H(zw)@zw,H(zu)@zu]; D=[H(w)@w,H(u)@u]; C=[1j*(H(z)@z-H(R@z)@(R@z)) for R,z in((Rm(0,b),zw),(Rm(1,b),zu))]; C[0]=C[0]-2*H(zw)@(Rm(0,b).T@zu)
    M=[c(X) for X in M]; K0=[c(D[0]),c(D[1])+M[0],M[1]]; K1=[c(X) for X in C]; z=[0*M[0]]
    out=dict(M=M,K0=K0,K1=K1,TT={'a':dict(V=M,T0=K0,T1=K1),0:dict(V=z,T0=z,T1=z)}); CC[0,q]=out; return out
def pieces(n,q,ex=12):
    """returns M' (list in A), K0', K1' (lists in A; K=K0+k K1), base tests P0a + g P0b (lists), restricted to index<q; built with ex more indices"""
    if (n,q) in CC: return CC[n,q]
    if n==0: return pieces0(q,ex)
    b=q+ex; I=np.eye(b); O=0*I; S=np.diag(np.ones(b-1),-1)
    Lp=-1j/(n*np.sqrt(2))*Up(n,b); Lm=1j/(n*np.sqrt(2))*Dn(n-1,b)
    Sp=1j/(n*np.sqrt(2))*Dn(n,b); Sm=-1j/(n*np.sqrt(2))*Up(n-1,b); R2=Dn(n,b)@Up(n,b)/n**2
    a=np.hstack([I,O]); w=np.hstack([O,I]); yp=a+Lp@w; ym=-S@a+Lm@w; Lu=Sp@yp+Sm@ym
    tp=[a,Lp@w]; tm=[-S@a,Lm@w]; tw=[w]          # tests with coordinates (a',x')
    Bs=[B(n+1,b),B(n,b),B(n-1,b)]; R=[Rm(n+1,b),Rm(n,b),Rm(n-1,b)]; Zt=[[X@t for t in T] for X,T in zip(Bs,(tp,tw,tm))]; Z=[X@y for X,y in zip(Bs,(yp,w,ym))]
    M=[0,0]; D=[0,0]; K1=[0,0]
    for T,y,Zt_,z,r in zip((tp,tw,tm),(yp,w,ym),Zt,Z,R):
        for i in range(len(T)):
            M[i]=M[i]+H(Zt_[i])@z; D[i]=D[i]+H(T[i])@y; K1[i]=K1[i]+1j*(H(Zt_[i])@z-H(r@Zt_[i])@(r@z))
    K0=padd(D,[0*D[0]]+M); K1[0]=K1[0]-SHEARF*np.sqrt(2)*H(Zt[1][0])@(R[1].T@Z[0]+Rm(n-1,b)@Z[2])
    m=[w,Lu]; Pa=[np.vstack([a,-Lu+R2@w]),np.vstack([O@a,R2@Lu])]; r2=Dn(n,b)@Up(n,b); Pg=[]; W=I
    for i in range(NG): Pg.append([np.vstack([O@a,W@w]),np.vstack([O@a,W@Lu])]); W=r2@W
       # tests, coordinates (a',x')
    s=np.r_[0:q,b:b+q]; full=np.r_[0:2*b]; cut=lambda X:X[np.ix_(s,s)]
    # base form T0=P^H K and V0=P^H M computed with the large size, then cut
    TT={}
    for nm,P in [('a',Pa)]+[(i,Pg[i]) for i in range(NG)]: TT[nm]=dict(V=[cut(X) for X in pmul(pH(P),M)],T0=[cut(X) for X in pmul(pH(P),K0)],T1=[cut(X) for X in pmul(pH(P),K1)])
    out=dict(M=[cut(X) for X in M],K0=[cut(X) for X in K0],K1=[cut(X) for X in K1],TT=TT); CC[n,q]=out; return out
def pv(P,A): return sum(A**i*X for i,X in enumerate(P))
def ev(n,q,k,A,g):
    """g: number or list of coefficients of G(r^2)"""
    c=pieces(n,q); t=c['TT']; g=np.atleast_1d(g); M=pv(c['M'],A); K=pv(c['K0'],A)+k*pv(c['K1'],A)
    V=pv(t['a']['V'],A); T=pv(t['a']['T0'],A)+k*pv(t['a']['T1'],A)
    for i,x in enumerate(g):
        if x: V=V+x*pv(t[i]['V'],A); T=T+x*(pv(t[i]['T0'],A)+k*pv(t[i]['T1'],A))
    return M,K,V,T
herm=lambda X:(X+H(X))/2
def pos(E): w,U=np.linalg.eigh(E); return (U*np.clip(w,0,None))@H(U)
def robust3(n,k1,k2,A1,A2,p,N,g,iters=9,safety=1.1,c=.35,goal=.1,kc=None):
    k0=kc or .6*k2+.4*k1; A0=(A1+A2)/2; M,K,V0,T0=ev(n,N,k0,A0,g); fam=len(M)//N
    d=np.sqrt(np.r_[2*np.ones(N),g*np.ones(N)]) if n else np.ones(N); dd=np.outer(d,d); Mi=np.linalg.inv(M)
    Tc,U=sl.schur(H(Mi@K),output='complex')
    if np.min(np.diag(Tc).real)<=0: return None,-9,0
    trs=sl.get_lapack_funcs('trsyl',(Tc,)); C=[ev(n,N,k,A,g) for k in(k1,k2) for A in((A1,A2) if A2>A1 else (A1,))]; best=(None,-9); s=np.r_[tuple(np.arange(p)+f*N for f in range(fam))]
    I=np.eye(fam*N); R=pos(c*I-herm(T0)/dd); wt=1. if len(C)==2 else .6
    for it in range(iters):
        Y,sc,info=trs(Tc,Tc,H(U)@(2*R*dd)@U,tranb='C'); F=herm(H(Mi)@herm(U@Y@H(U)/sc)@Mi)[np.ix_(s,s)]; mn=9; add=0
        for Mv,Kv,Vv,Tv in C:
            T=herm(Tv+H(Mv[s])@(F@Kv[s]))/dd; w,W=np.linalg.eigh(T); mn=min(mn,w[0]); m=w<c; add=add+(W[:,m]*(c-w[m]))@H(W[:,m])
        if mn>best[1]: best=(F,mn)
        if mn>goal: break
        R=R+safety*wt*add
        if np.linalg.norm(R)>1e9: break
    return best[0],best[1],it
def pack(F): return (np.tril(F.real)+np.triu(F.imag.T,1)).astype(np.float32)          # Re F in the lower triangle, Im F_ij (i>j) in the upper
def unpack(G): G=G.astype(float); L=np.tril(G,-1)+1j*np.triu(G,1).T; return L+L.conj().T+np.diag(np.diag(G))
GS=[1.5*2.**-i for i in range(0,14)]
def tailq(n,k,A,want):
    """list of (q,g), best first"""
    if n==0:
        q=4
        while long2.tail(0,q,k,A,1.)<want: q+=1
        return [(q,1.)]
    out=[]
    for g in GS:
        g=float(np.float32(g/n**2)); q=4
        while q<700 and long2.tail(n,q,k,A,g)<want: q=q+1 if q<40 else int(q*1.05)
        if q<700: out.append((q,g))
    return sorted(out)
def attempt(n,A1,A2,k1,k2,stat):
    f=[float(x) for x in(A1,A2,k1,k2)]; kk=(f[3]/max(n,1))**(1/3.)
    for want,l,c2 in((.03,12,1.),(.03,12,1.6),(.012,20,2.4)):
        L=tailq(n,f[3],f[1],want)
        qm=L[0][0] if L else 0; L=sorted([x for x in L if x[0]<=1.6*qm+6],key=lambda x:abs(np.log(x[1]*max(n,1)**2/(.3*(1+f[1]*1.5/max(n,1)**2)))))
        for q0,g in L[:3]:
            p=int(6+c2*kk); q=max(p+6,q0); p=max(p,min(q-6,int(p*1.3))); F,mn,it=robust3(n,f[2],f[3],f[0],f[1],p,p+14,g); stat['t']+=1
            if F is None or mn<.06: stat['m']=max(stat.get('m',-9),mn); continue
            G=pack(F); r=long2.check(n,[str(x) for x in(A1,A2,k1,k2)],p,q,l,g,unpack(G),maxcells=24)
            if r[0]: return dict(n=n,box=[str(x) for x in(A1,A2,k1,k2)],p=p,q=q,l=l,g=g,mn=round(float(mn),3),cells=r[2]),G
            stat['r']=stat.get('r',0)+1; stat['last']=r[1]
    return None
def cover_n(n,K,Am,verb=False):
    out=[]; stack=[]; k2=K; stat=dict(t=0); ratio=Fr(2)
    def sweep(k1,k2,depth):
        """A from 0 to Am on [k1,k2]; returns list or None"""
        A=Fr(0); w=Am; res=[]
        while A<Am:
            w=min(w,Am-A); r=attempt(n,A,A+w,k1,k2,stat)
            if r: res.append(r); A+=w; w=w*2
            else:
                w=w/2
                if w<Am/2**(5 if k1>0 else 3) and w<Fr(1,40): return None
        return res
    while k2>0:
        k1=Fr(0) if k2<=30*max(n,1) else k2/ratio; tries=0
        while True:
            r=sweep(k1,k2,0)
            if r is not None: break
            k1=(k1+k2)/2 if k1>0 else k2/2; tries+=1
            if tries>7: return None,stat
        out+=r; k2=k1; ratio=Fr(2)
    return out,stat
if __name__ == "__main__":
    name, K, Am, n0, n1 = sys.argv[1], Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); at = i = 0; blob = []; out = open(name+'.jsonl', 'w')
    for n in range(n0, n1+1):
        CC.clear(); r, stat = cover_n(n, K, Am)
        if r is None: sys.exit('no cover found for n = %d' % n)
        for c, G in sorted(r, key=lambda x: -x[0]['q']-x[0]['l']):
            i += 1; out.write(json.dumps(dict(id=f'{name}-{i:04d}', n=n, box=c['box'], p=c['p'], q=c['q'], l=c['l'], g=c['g'], N=len(G), at=at))+'\n'); blob.append(G.ravel()); at += G.size
        print('n', n, 'boxes', len(r), flush=True)
    np.save(name+'.npy', np.concatenate(blob)); print('RESULT search', name, i, 'boxes')

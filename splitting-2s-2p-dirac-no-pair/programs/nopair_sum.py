#!/usr/bin/env python3
"""Second order perturbation theory in e for 2s_1/2 and 2p_1/2 in the no-pair model (floating point; NOT part of the proof).
H = P_+(D - e alpha.A)P_+ + H_f, P_+ = positive spectral projection of the Dirac operator D with the Coulomb field; full factor exp(ikx), all
partial waves, photons alpha^2 < k < Lam:
  dE_a = -(al/pi) int k dk sum_{J,type,n: E_n>0} (2J+1)(J+1)/J |<n||t_J||a>|^2/(2j_a+1)/(E_n-E_a+k)
T = (dE_2s-dE_2p)/al^5,  remainder = T-(1/(6 pi)) log(Lam/al^2).
Method: B-splines with dual kinetic balance, sum over all positive states of the radial Dirac operator.
Usage: nopair_sum.py [LAM alpha1 alpha2 ...] [--control].  Default: 0.3 0.3 0.2 0.1 (about 15 s, 100 MB).
--control: deliberate mistake, the part of the electric multipoles that makes the photon transversal is left out. The remainder must then explode."""
import sys,os,time,resource
import numpy as np, scipy.linalg as sl
from scipy.special import spherical_jn
def rss():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if r>400: sys.exit("RESULT fail: memory %.0f MB"%r)
    return r
from math import lgamma,exp,sqrt,pi
def w3(j1,j2,j3):   # 3j (j1 j2 j3; -1/2 0 1/2), j1,j3 half-integer, j2 integer: Racah
    m1,m2,m3=-0.5,0.0,0.5
    if j3>j1+j2 or j3<abs(j1-j2): return 0.0
    f=lambda x: lgamma(x+1)
    d=0.5*(f(j1+j2-j3)+f(j1-j2+j3)+f(-j1+j2+j3)-f(j1+j2+j3+1)+f(j1+m1)+f(j1-m1)+f(j2+m2)+f(j2-m2)+f(j3+m3)+f(j3-m3))
    s=0.0
    for t in range(0,int(j1+j2+j3)+2):
        a=[t,j3-j2+t+m1,j3-j1+t-m2,j1+j2-j3-t,j1-t-m1,j2-t+m2]
        if min(a)<-1e-9: continue
        s+=(-1)**t*exp(d-sum(f(x) for x in a))
    return (-1)**int(round(j1-j2-m3))*s
def ck(ki,kj,J):
    ji,jj=abs(ki)-.5,abs(kj)-.5; li=ki if ki>0 else -ki-1; lj=kj if kj>0 else -kj-1
    if (li+lj+J)%2 or J<abs(ji-jj) or J>ji+jj: return 0.0
    # (2ji+1)(2jj+1)(jj J ji;-1/2 0 1/2)^2 -> amplitude; for |kj|=1 closed and stable
    return sqrt((2*ji+1)*(2*jj+1))*w3(jj,J,ji)
def bspl(t,j,x,k):
    """values of the k B-splines of order k that live on [t_j,t_{j+1}] (vectorised in j); returns (nint,nq,k)"""
    B=np.ones(x.shape+(1,))
    for m in range(2,k+1):
        N=np.zeros(x.shape+(m,))
        for r in range(m-1):            # spline index i=j-m+2+r of order m-1
            tl=t[j-m+2+r][:,None]; tr=t[j+1+r][:,None]; c=B[...,r]/(tr-tl)
            N[...,r]+=(tr-x)*c; N[...,r+1]+=(x-tl)*c
        B=N
    return B
def dspl(t,j,B,k):
    """derivative values from the values B of order k-1"""
    N=np.zeros(B.shape[:-1]+(k,))
    for r in range(k-1):
        c=(k-1)*B[...,r]/(t[j+1+r]-t[j-k+2+r])[:,None]; N[...,r]-=c; N[...,r+1]+=c
    return N
class Rad:
    def __init__(s,al,Lam,ord=9,fac=1.0):
        s.al=al; R=34.0/al; h=fac*min(0.605/max(Lam,0.05),0.45/al); s.o=ord
        g=[0.0]; r=2e-4/fac
        while r<4*h: g.append(r); r*=1+0.32*fac
        n=int((R-g[-1])/h)+1
        g=np.array(g+list(g[-1]+(R-g[-1])*np.arange(1,n+1)/n))
        t=np.concatenate([[0]*(ord-1),g,[R]*(ord-1)]).astype(float)
        x,w=np.polynomial.legendre.leggauss(ord+3)
        a,b=g[:-1],g[1:]; s.r=(a+b)[:,None]/2+(b-a)[:,None]/2*x; s.w=(b-a)[:,None]/2*w
        j=np.arange(ord-1,ord-1+len(a)); s.j0=j-ord+1
        s.B=bspl(t,j,s.r,ord); s.B1=dspl(t,j,bspl(t,j,s.r,ord-1),ord)
        s.B2=dspl(t,j,dspl(t,j,bspl(t,j,s.r,ord-2),ord-1),ord)
        s.Nt=len(t)-ord; s.keep=np.arange(1,s.Nt-2); s.N=len(s.keep)
        s.idx=s.j0[:,None]+np.arange(ord)
    def loc(s,k):
        r=s.r[...,None]; B,B1,B2=s.B,s.B1,s.B2
        return (B,-.5*(B1-k*B/r)),(-.5*(B1+k*B/r),B),(B1+k*B/r,-.5*(B2+(k-k*k)*B/r**2))
    def mat(s,F,w,G):   # sum over quadrature points, 2x2 blocks -> dense
        n=s.Nt; M=np.zeros((2*n,2*n)); I=s.idx
        for a in range(2):
            for b in range(2):
                e=np.einsum('iqa,iq,iqb->iab',F[a],w,G[b],optimize=True)
                np.add.at(M,(a*n+I[:,:,None],b*n+I[:,None,:]),e)
        kk=np.concatenate([s.keep,n+s.keep]); return M[np.ix_(kk,kk)]
    def solve(s,k):
        P,Q,DP=s.loc(k); w=s.w; V=-s.al/s.r
        X=s.mat(DP,w,Q); H=s.mat(P,w*(V+1),P)+s.mat(Q,w*(V-1),Q)-X-X.T; del X
        S=s.mat(P,w,P)+s.mat(Q,w,Q)
        E,C=sl.eigh(H,S,overwrite_a=True,overwrite_b=True); m=E>0
        return E[m],C[:,m],P,Q
    def fun(s,c,F):     # radial function of coefficient vector c
        f=np.zeros(2*s.Nt); f[np.concatenate([s.keep,s.Nt+s.keep])]=c
        return sum(np.einsum('iqa,ia->iq',F[a],f[a*s.Nt+s.idx]) for a in range(2))
    def proj(s,f,F):    # f (nk,nint,nq) including weights -> (nk,2N)
        o=np.zeros((f.shape[0],2*s.Nt))
        for a in range(2):
            e=np.einsum('kiq,iqa->kia',f,F[a],optimize=True)
            np.add.at(o,(slice(None),a*s.Nt+s.idx),e)
        return o[:,np.concatenate([s.keep,s.Nt+s.keep])]
CONTROL=False
def run(al,Lam,nk=14,fac=1.0,tol=1e-9):
    R=Rad(al,Lam,fac=fac); st={}
    ex=1/sqrt(1+al**2/(1+sqrt(1-al**2))**2)
    for nm,k,i in (("2s",-1,1),("2p",1,0)):
        E,C,P,Q=R.solve(k); st[nm]=(k,E[i],R.fun(C[:,i],P),R.fun(C[:,i],Q))
    print("alpha %.5f N %d  E2s-exact %.1e E2p-exact %.1e"%(al,R.N,st["2s"][1]-ex,st["2p"][1]-ex),flush=True)
    x,wx=np.polynomial.legendre.leggauss(nk); lo,hi=np.log(al**2),np.log(Lam)
    ks=np.exp((lo+hi)/2+(hi-lo)/2*x); wk=wx*(hi-lo)/2*ks
    tot={a:np.zeros(nk) for a in st}; nor={a:np.zeros(nk) for a in st}
    small=0
    for K in range(1,2000):
        add=0.0
        jn={}
        for J in (K-1,K):       # j_n=K-1/2, j_a=1/2 -> J=K-1,K
            if J<1: continue
            z=ks[:,None,None]*R.r; j=spherical_jn(J,z); dj=spherical_jn(J,z,derivative=True); jn[J]=(j,dj+j/z,j/z)
        for k in (K,-K):
            E,C,P,Q=R.solve(k)
            for a,(ka,Ea,Pa,Qa) in st.items():
                for J in jn:
                    j,e1,e2=jn[J]
                    sp=lambda f,U,V: (R.proj(f*(R.w*U),P),R.proj(f*(R.w*V),Q))
                    c=ck(-k,ka,J)
                    if c: # magnetic type
                        p,q=sp((k+ka)/(J+1)*j,Qa,Pa); M=c*(p+q)
                    else:
                        c=ck(k,ka,J)
                        if not c: continue
                        p,q=sp(-(k-ka)/(J+1)*e1,Qa,Pa); p2,q2=sp(J*e2,Qa,-Pa); M=c*(p+q+p2+q2) if not CONTROL else c*(p+q)
                    A=(M@C)**2*(2*J+1)*(J+1)/J/2
                    v=A/(E[None,:]-Ea+ks[:,None]); v=v.sum(1); tot[a]+=v; nor[a]+=A.sum(1); add=max(add,v.max()/tot[a].max())
        small=small+1 if add<tol else 0
        if small>=2: break
    d={a:-(al/pi)*np.sum(wk*ks*tot[a]) for a in st}
    D=(d["2s"]-d["2p"])/al**5; lead=np.log(Lam/al**2)/(6*pi)
    rss(); print("VALUE alpha %.5f Lam %.2f Kmax %d dE2s %.10e dE2p %.10e T %.5f remainder %.5f"%(al,Lam,K,d["2s"],d["2p"],D,D-lead),flush=True)
    return D-lead
if __name__=="__main__":
    args=[a for a in sys.argv[1:] if a!="--control"]; CONTROL="--control" in sys.argv
    Lam=float(args[0]) if args else 0.3; al=[float(a) for a in args[1:]] or [0.3,0.2,0.1]
    nk=int(os.environ.get("NK","14")); fac=float(os.environ.get("FAC","1"))
    rem=[run(a,Lam,nk=nk,fac=fac) for a in al]
    # a term of order alpha^4 or alpha^3 would make the remainder grow like 1/alpha or 1/alpha^2; bounded means here |remainder|<0.2
    ok=all(abs(r)<0.2 for r in rem); print("RESULT "+("ok" if ok else "fail")+": largest |remainder| %.4f"%max(abs(r) for r in rem))

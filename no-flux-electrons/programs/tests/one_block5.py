# Block of five sites, attractive Hubbard, hopping -t*sigma_xy (pentagon signs), on-site -U(n-1/2)(n-1/2); constants J_0, Delta, gaps.
# Second program (two_blocks.py) checks J_0, Delta from the spectrum of two coupled blocks.
import numpy as np, itertools, resource
n=5
sig=np.zeros((n,n))
for x in range(n):
    for y in range(n):
        if x!=y: sig[x,y]=1 if (x-y)%5 in (1,4) else -1
def basis(k): return [sum(1<<i for i in c) for c in itertools.combinations(range(n),k)]
B={k:basis(k) for k in range(n+1)}; I={k:{b:i for i,b in enumerate(B[k])} for k in B}
def hop1(k,M):
    H=np.zeros((len(B[k]),)*2)
    for j,b in enumerate(B[k]):
        for y in range(n):
            if b>>y&1:
                s1=(-1)**bin(b&((1<<y)-1)).count('1'); b1=b^(1<<y)
                for x in range(n):
                    if not b1>>x&1 and M[x,y]!=0:
                        s2=(-1)**bin(b1&((1<<x)-1)).count('1'); H[I[k][b1|1<<x],j]+=s1*s2*M[x,y]
    return H
def ann(k,v):  # sum_x v_x c_x : k -> k-1, one spin species
    A=np.zeros((len(B[k-1]),len(B[k])))
    for j,b in enumerate(B[k]):
        for x in range(n):
            if b>>x&1: A[I[k-1][b^(1<<x)],j]+=v[x]*(-1)**bin(b&((1<<x)-1)).count('1')
    return A
def H(nu,nd,t,U):
    T=-t*sig
    h=np.kron(hop1(nu,T),np.eye(len(B[nd])))+np.kron(np.eye(len(B[nu])),hop1(nd,T))
    d=np.array([sum(((a>>x&1)-.5)*((b>>x&1)-.5) for x in range(n)) for a in B[nu] for b in B[nd]])
    return h-U*np.diag(d)
def run(t,U,verbose=False):
    E={}; V={}
    for nu in range(n+1):
        for nd in range(nu+1):
            w,v=np.linalg.eigh(H(nu,nd,t,U)); E[nu,nd]=E[nd,nu]=w; V[nu,nd]=v
            if nu!=nd: V[nd,nu]=None
    e0=E[3,3][0]; allw=np.sort(np.concatenate([E[a,b] for a in range(n+1) for b in range(n+1)]))-e0
    one=np.ones(n)
    fp=V[3,3][:,0].reshape(10,10); fm=V[2,2][:,0].reshape(10,10)
    # modes order: up then down; c_dn carries (-1)^{N_up}
    def spec(nu,nd):
        w,v=(E[nu,nd],V[nu,nd]) if V[nu,nd] is not None else np.linalg.eigh(H(nu,nd,t,U)); return w-e0,v
    A3=ann(3,one)
    upfp=(A3@fp).ravel()            # a_up f+ : (2,3)
    dnfp=((-1)**3*(fp@A3.T)).ravel() # a_dn f+ : (3,2)
    # a_dn^* f- in (2,3); a_up^* f- in (3,2)
    dsfm=((-1)**2*(fm@A3)).ravel(); usfm=(A3.T@fm).ravel()
    def pint(p,q,w): # int_0^inf p(s)q(s) ds, p=sum p_k e^{-w_k s}
        return p@(1/(w[:,None]+w[None,:]))@q
    w23,v23=spec(2,3); w32,v32=spec(3,2)
    r_du=(v23.T@dsfm)*(v23.T@upfp)   # <f-|a_dn e^{-sk} a_up|f+>
    r_ud=(v32.T@usfm)*(v32.T@dnfp)
    J0=2*(pint(r_du,r_du,w23)+pint(r_ud,r_ud,w32))
    # mixed: <f|a*_s e a_s|f> and <f|a_s e a*_s|f>, up only, times 2 for spin
    A2=ann(2,one); A4=ann(4,one)
    w12,v12=spec(1,2); w43,v43=spec(4,3)
    m1p=(v23.T@upfp)**2; m1m=(v12.T@(A2@fm).ravel())**2
    m2p=(v43.T@(A4.T@fp).ravel())**2; m2m=(v32.T@usfm)**2
    def zz(p,wp,m,wm): return .25*(pint(p,p,wp)+pint(m,m,wm)-2*p@(1/(wp[:,None]+wm[None,:]))@m)
    Z=2*(zz(m1p,w23,m1m,w12)+zz(m2p,w43,m2m,w32))
    return J0,4*Z/J0,allw[:6],E[2,2][0]-e0, r_du.sum(), r_ud.sum()
if __name__=="__main__":
    for U in (100.,40.,20.,10.,6.,4.,3.,2.,1.,.5):
        J0,D,g,dd,a,b=run(1.,U); j=max(D+np.sqrt(D*D*(2*m+1)**2+12-m*(m+1)) for m in range(3))
        print(f"U/t={U:6.1f} J0*U={J0*U:9.4f} Delta={D:.5f} jD={j:.4f} nu={np.sqrt(j*.252732):.4f} levels(first 6)={np.array2string(g,precision=4)} e4-e6={dd:.1e} overlap={abs(a):.3f}")
    print("limit U->inf: J0*U=36, Delta=1/9; memory MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

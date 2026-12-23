# Test set two, floating point: (a) the trace estimate Tr W_0 phi(Delta_A) <= alpha sum W_0 + beta of Section 6 on L = 4, 6 (d = 3) with fluxes; (b) the bound H_0(L) for
# finite L; (c) a sharper control for Gaussian domination.  The program stops itself at 500 MB.
import numpy as np, sys, resource
from functools import reduce
from math import pi
rng=np.random.default_rng(5); d=3; jd=np.sqrt(12.); kap=np.sqrt(5)/(2*np.sqrt(jd))
def ab(L,N):
    c=2*np.cos(2*pi*np.arange(L)/L); y=((c[:,None,None]+c[None,:,None]+c[None,None,:]).ravel()/6)**2; y,m=np.unique(np.round(y,14),return_counts=True); a=1.; pw=np.ones_like(y); S=0.
    for n in range(N): S+=a*(m*pw).sum()/L**3; a*=(2*n+1)/(2*n+2); pw=pw*y
    return S/np.sqrt(6),np.sqrt(6)*a*(m*pw).sum()                              # alpha, beta = 6^(1/2) a_N V p_2N
def field(L,kind):
    A=np.zeros((L,L,L,3))
    if kind=="random": A=rng.uniform(-pi,pi,A.shape)
    if kind=="weak random": A=.2*rng.uniform(-pi,pi,A.shape)
    if kind=="uniform k=1":
        x,y=np.meshgrid(range(L),range(L),indexing="ij"); A[...,1]=(2*pi*x/L**2)[:,:,None]; A[L-1,:,:,0]=-(2*pi*np.arange(L)/L)[:,None]
    if kind=="Dirac + return": x=np.arange(L); A[1,:,:,1]=pi
    if kind=="pi flux": A[...,1]=(pi*np.arange(L))[:,None,None]; A[...,2]=(pi*(np.arange(L)[:,None]+np.arange(L)[None,:]))[:,:,None]
    if kind=="twist": A[...,0]=pi/L
    return A
def lap(L,A):
    ix=np.arange(L**3).reshape(L,L,L); h=np.zeros((L**3,)*2,complex)
    for m in range(3): t=np.roll(ix,-1,axis=m); h[ix.ravel(),t.ravel()]+=np.exp(1j*A[...,m]).ravel()
    return h+h.conj().T
for L in (4,6):
    V=L**3; al,be=ab(L,L*L); out=[]
    for kind in ("random","weak random","uniform k=1","Dirac + return","pi flux","twist"):
        h=lap(L,field(L,kind)); l,u=np.linalg.eigh(6*np.eye(V)-h); worst=0
        if l[0]<1e-9: out.append(kind+": l_1=0"); continue
        ph=((abs(u)**2)@np.sqrt(6/(l*(12-l)))); q=(u*l**-.5)@u.conj().T
        for t in range(4):
            w=np.ones(V) if t==0 else rng.random(V)**(2*t); w=w/np.linalg.eigvalsh(q@(w[:,None]*q))[-1]; worst=max(worst,(w*ph).sum()/(al*w.sum()+be))
        out.append("%s: l_1=%.3f ratio %.3f"%(kind,l[0],worst))
    print("RESULT (a) L",L,"alpha %.4f beta %.4f |"%(al,be),"; ".join(out),"(must be <= 1)",flush=True)
s=np.linspace(1e-4,.4,2000); f=np.concatenate([[0],np.cumsum(.5*(1/(1+kap*np.log(1/(1-(s[1:]+s[:-1])/2))))*np.diff(s))])+s[0]/2
for L in (4,6,8,16,32,64):
    r=[]
    for N in sorted({max(4,int(c*L*L)) for c in (.2,.35,.5,1,2)}):
        al,be=ab(L,N); g=f-np.sqrt(jd)*(1-np.sqrt(1-s))*al; p=np.sqrt(jd)*(1-np.sqrt(1-s))*be
        for g2 in (1.,100.):
            c=np.where(g>0,1/(1/(2*np.maximum(g,1e-30))+g2/(2*pi**2)),0)-p/L; r.append((g2,g2/(2*pi)*c.max(),al,be,g.max()))
    print("RESULT (b) L",L,"alpha_L (N=L^2) %.5f, coefficient a(L) = %.5f; H_0(L) for g^2 = 1, 100: %s"%(ab(L,L*L)[0],[q for q in r if abs(q[2]-ab(L,L*L)[0])<1e-12][0][4],["%.5f"%max(0,max(q[1] for q in r if q[0]==g)) for g in (1.,100.)]),flush=True)
# (c) second order in h at A = 0: smallest c with H_0(h) with c|h|^2 >= E(0), ring of 4, 6 and 2x2x2 (true threshold), and lowest eigenvalue slightly below it
def ring(dims):
    st=list(np.ndindex(*dims)); ix={c:i for i,c in enumerate(st)}; b=[]
    for c in st:
        for m in range(len(dims)): e=list(c); e[m]=(e[m]+1)%dims[m]; b.append((ix[c],ix[tuple(e)]))
    V=len(st); low=np.array([[0,1.],[0,0]]); S=[reduce(np.kron,[low if y==x else np.eye(2) for y in range(V)]) for x in range(V)]
    H=-sum(S[x].T@S[y]+S[y].T@S[x] for x,y in b); w,u=np.linalg.eigh(H); v=u[:,0]; D=[S[x]-S[y] for x,y in b]; R=(u/np.where(w-w[0]>1e-9,w-w[0],np.inf))@u.T
    X=np.array([q@v for q in D]); Y=np.array([q.T@v for q in D]); K=X@R@X.T+Y@R@Y.T; e,q=np.linalg.eigh(K); c=e[-1]; h=q[:,-1]*.15; Dh=sum(a*z for a,z in zip(h,D)); lo=lambda c:np.linalg.eigvalsh(H-Dh-Dh.T)[0]+c*h@h-w[0]
    print("RESULT (c)",dims,"needed factor in front of |h|^2 at A = 0: %.4f (allowed 1); at |h| = 0.15: factor 1 gives %+.2e, factor %.3f gives %+.2e (control, must be negative)"%(c,lo(1),.85*c,lo(.85*c)),flush=True)
for q in ((4,),(6,),(4,2),(2,2,2)): ring(q)
print("END rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

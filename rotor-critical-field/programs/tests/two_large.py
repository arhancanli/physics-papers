# 4x2 torus (8 sites, 16 bonds), matrix-free, cut 2 and 3 (expected 250 MB), and sharper controls of (2.3) on the 2x2 torus.
import numpy as np, scipy.linalg as la, sys, resource, time, re, os
from scipy.sparse.linalg import eigsh, LinearOperator
from math import pi, sqrt
here=os.path.dirname(os.path.abspath(__file__)); src=open(os.path.join(here,'two_diagonalisation.py')).read(); exec(src[:src.index('print("== (2.3)')])   # lattice, Dmat, maxW, Arr of two_diagonalisation.py
rng=np.random.default_rng(11)
class Big:
    def __init__(s,cut,off=0.):
        s.V,s.b=lattice('4x2'); V=s.V; c=np.zeros((1,0),dtype=np.int8)
        for i in range(V):
            c=np.concatenate([np.column_stack([c,np.full(len(c),x,dtype=np.int8)]) for x in range(-cut,cut+1)]); c=c[abs(c.sum(1,dtype=np.int32))<=(V-1-i)*cut]
        pw=np.array([(2*cut+1)**(V-1-i) for i in range(V)],dtype=np.int64); key=(c.astype(np.int64)+cut)@pw; o=np.argsort(key); c=c[o]; key=key[o]
        s.dim=len(c); s.n2=((c-off).astype(float)**2).sum(1); s.h={}
        for x,y in {tuple(sorted(b)) for b in s.b}:
            ok=np.nonzero((c[:,x]>-cut)&(c[:,y]<cut))[0].astype(np.int32); s.h[x,y]=(np.searchsorted(key,key[ok]-pw[x]+pw[y]).astype(np.int32),ok)
    def e0(s,U,D,v0=None):
        def mv(v):
            v=v.ravel(); w=(U/2*s.n2)*v
            for (x,y),(t,o) in s.h.items(): k=D[x,y]/2; w[t]+=k*v[o]; w[o]+=np.conj(k)*v[t]
            return w
        r=eigsh(LinearOperator((s.dim,s.dim),matvec=mv,dtype=complex),k=1,which='SA',tol=1e-8,ncv=12,return_eigenvectors=False)[0]; guard(); return r
As=[rng.uniform(-pi,pi,16)*f for f in (.3,1,1)]
class A8: V=8; b=lattice('4x2')[1]
for U in (3.,6.,9.):
    res={}
    for cut in (2,3):
        a=Big(cut); E0=a.e0(U,Dmat(A8,np.zeros(16))); res[cut]=[E0]+[a.e0(U,Dmat(A8,A))-E0 for A in As]; dim=a.dim; del a
    for i,A in enumerate(As):
        val,W,cost,l1=maxW(Dmat(A8,A),U); D=Dmat(A8,A); w=l1*np.ones(8)*.98; cs=sqrt(U/2)*(np.sqrt(la.eigvalsh(D)).sum()-np.sqrt(la.eigvalsh(D-np.diag(w))).sum()); dE=res[3][i+1]
        print("4x2 U/J",U,"dim",dim,"dE cut2 %.5f cut3 %.5f"%(res[2][i+1],dE),"max RHS %.5f margin %.5f"%(val,dE-val),"needed/allowed(uniform W) %.4f"%((w.sum()/2-dE)/cs),flush=True)
print("== controls on 2x2 with double bonds (multiplication W only); a negative margin = control fails as it must")
a=Arr('2x2',11)
for U in (.05,1.,4.):
    E0=a.e0(U,Dmat(a,np.zeros(8))/2,-8.); m={}
    for i in range(60):
        A=rng.uniform(-pi,pi,8)*rng.choice([.2,.5,1]); D=Dmat(a,A); dE=a.e0(U,D/2,-8.)-E0
        # effective U in maxW rescales the cost: cost factor f <-> U f^2 ; factor g on (J/2) sum W: g*maxW(U/g^2)
        for name,g,f in (('as stated',1,1),('J/2 x1.1',1.1,1),('J/2 x1.5',1.5,1),('cost x0.8',1,.8),('cost x0.6',1,.6),('cost x0.5',1,.5)): m[name]=min(m.get(name,9),dE-g*maxW(D,U*(f/g)**2)[0])
    print("U/J",U,{k:round(v,5) for k,v in m.items()},flush=True)
print("RESULT ed2 maxrss MB",guard())

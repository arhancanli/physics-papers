# relativistic shift of K-L3 and K-L2: Dirac minus Schroedinger, both self-consistent in the local (LDA exchange) potential with half a hole in 1s and half a hole in 2p; point nucleus, no Breit, no QED
# usage: shift.py Z,Z,...   (uses the class Atom of atoms.py)
import os,sys,resource,numpy as np
exec(compile(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'atoms.py')).read().split('cf={')[0],'atoms.py','exec'))
cc=137.035999
order=[(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(3,2),(4,1),(5,0),(4,2),(5,1),(6,0),(4,3),(5,2)]
def conf(Z):
    o={};n=Z
    for q in order:
        k=min(n,4*q[1]+2); 
        if k: o[q]=k
        n-=k
    if Z in(24,42): o[(3 if Z==24 else 4,2)]+=1;o[(4 if Z==24 else 5,0)]-=1
    if Z in(29,47): o[(3 if Z==29 else 4,2)]+=1;o[(4 if Z==29 else 5,0)]-=1
    return o
def pot(A,rho): return -A.Z/A.r+A.Y(0,rho)[:,0]-(3/np.pi*rho/(4*np.pi*A.r**2))**(1/3)
def diracall(A,V,kap,n):
    l=kap if kap>0 else -kap-1; b=A.B[l]; e=A.D[l]+kap*b/A.r[:,None]; Wt=A.W[:,None]
    T=.5*e.T@(Wt*e);VV=b.T@(Wt*V[:,None]*b);WW=e.T@(Wt*V[:,None]*e)/(4*cc*cc);X=A.X[l];q,v=np.linalg.eigh(X.T@T@X);Y=X@(v/np.sqrt(q))
    a=X.T@VV@X;o=X.T@T@Y*np.sqrt(2)*cc;d=Y.T@(WW-T)@Y*2*cc*cc
    E,U=np.linalg.eigh(np.block([[a,o],[o.T,d]])); i0=np.searchsorted(E,-cc*cc); U=U[:,i0:i0+n]; nx=X.shape[1]
    G=b@(X@U[:nx]);F=e@(Y@U[nx:])/np.sqrt(2); return E[i0:i0+n],G**2+F**2
def scf(A,rel,sub):   # sub: which 2p level carries the half hole (-2: 3/2, 1: 1/2)
    c=conf(A.Z);Z=A.Z;V=-Z/A.r+(Z-1)*(1-1/(1+(np.exp(np.minimum(A.r/.8,300))-1)*Z**.4*.8))/A.r;old=None;rho=None
    for t in range(150):
        new=0;ev={}
        for l in range(4):
            ns=sorted(n for n,L in c if L==l)
            if not ns: continue
            for kap in ([-l-1]+([l] if l and rel else [])):
                if rel: e,d=diracall(A,V,kap,len(ns))
                else:
                    e,u=A.eig(l,A.H[l]+A.B[l].T@(A.W[:,None]*(V+Z/A.r)[:,None]*A.B[l]));e=e[:len(ns)];d=(A.B[l]@u[:,:len(ns)])**2
                g=2*abs(kap) if rel else 4*l+2
                for i,n in enumerate(ns):
                    q=c[(n,l)]*g/(4*l+2)
                    if (n,l)==(1,0): q-=.5
                    if (n,l)==(2,1) and (not rel or kap==sub): q-=.5
                    new=new+q*d[:,i]
                ev[(l,kap)]=e[0]
        w=ev[(1,sub if rel else -2)]-ev[(0,-1)]
        if old is not None and abs(w-old)<1e-7*Z: break
        old=w;rho=new if rho is None else .6*rho+.4*new;V=pot(A,rho)
    return w
for tok in sys.argv[1].split(','):
    Z=int(tok);A=Atom(Z,30,zmax=20);nr=scf(A,0,-2);r3=scf(A,1,-2);r2=scf(A,1,1)
    if Z in(29,80):
        for kap,n in((-1,1),(-2,2),(1,2)): print('  Dirac control, hydrogen-like ion, kappa',kap,'error',diracall(A,-Z/A.r,kap,1)[0][0]-cc*cc*((1+(Z/cc/(n-abs(kap)+np.sqrt(kap*kap-(Z/cc)**2)))**2)**-.5-1))
    print(f"Z {Z} LDA nonrel {nr:.4f} shift KL3 {r3-nr:.4f} KL2 {r2-nr:.4f} hartree",flush=True)
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

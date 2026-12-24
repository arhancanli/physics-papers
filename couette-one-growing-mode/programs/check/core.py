"""Check program, written from the statement and the formulas only; no import from the folders one and two. Symmetric fields:
 pol: v=(phi' X'Z/k^2, phi XZ, phi' XZ'/k^2);  tor: (psi XZ'/k, 0, -psi X'Z/k);  (0,0): (psi,0,0)
 psi_j=-(1-y^2)P_j'/(j(j+1)) , phi_j=(1-y^2)^2 P_j''/((j-1)j(j+1)(j+2)), times sqrt(j+1/2) : psi'=phi''=P_j normalised."""
import numpy as np, math, sys, time, resource, os
from flint import arb, ctx
DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','data','')
ctx.prec=400; al,ga=1.14,2.5
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
def fl(x):
    assert x.rad()<=abs(x.mid())*arb(2)**-80 or abs(x)<arb(2)**-200,x
    return float(x.mid())
def prof(Jm,nodes):
    """F[lev,j,q]: lev 0,1,2 = phi,phi',phi''; 3,4 = psi,psi' for j=0..Jm (rows below the first index are zero)"""
    F=np.zeros((5,Jm+1,len(nodes)))
    for q,y in enumerate(nodes):
        P=[arb(1),y];d=[arb(0),arb(1)];dd=[arb(0),arb(0)]
        for j in range(1,Jm+1):
            P.append(((2*j+1)*y*P[j]-j*P[j-1])/(j+1)); d.append(d[j-1]+(2*j+1)*P[j]); dd.append(dd[j-1]+(2*j+1)*d[j])
        w=1-y*y
        for j in range(1,Jm+1):
            s=(arb(2*j+1)/2).sqrt();ps=-w*d[j]/(j*(j+1))*s;F[4,j,q]=fl(P[j]*s);F[3,j,q]=fl(ps)
            if j>1: F[2,j,q]=F[4,j,q];F[1,j,q]=F[3,j,q];F[0,j,q]=fl(w*w*dd[j]/((j-1)*j*(j+1)*(j+2))*s)
    return F
def gauss(Q):
    r=[arb.legendre_p_root(Q,k,weight=True) for k in range(Q)];return [a for a,_ in r],np.array([fl(b) for _,b in r])
# symmetry: inversion u(-x)=-u(x) and [u,v,w](x,y,z)=[u,v,-w](x+Lx/2,y,Lz/2-z)
def XZ(ty,l,n,j):
    """types of X and Z (0 cos, 1 sin) of the potential with profile index j; None if there is no such field"""
    if l+n==0: return (0,0) if ty==1 and j%2==0 else None        # psi_j has parity j+1; the mean flow is odd in y
    odd=(l+n)%2
    if ty==0: Z=odd; pj=j%2; X=(1+pj+Z)%2                         # v=phi X Z is odd under inversion; phi_j has parity j
    else: Z=1-odd; pj=(j+1)%2; X=(pj+Z)%2                          # wall-normal vorticity is even
    return None if (X and l==0) or (Z and n==0) else (X,Z)
mult=lambda l,n:(1+(l>0))*(1+(n>0)); K2=lambda l,n:(al*l)**2+(ga*n)**2
def tc(t,l,s): return 1.+0j if l==0 else (.5+0j if t==0 else -.5j*s)
def hat(ty,l,n,t,s,r):
    """Fourier coefficient at (s l, r n): list over x,y,z of (factor, level offset) ; level offsets relative to 0 (pol) or 3 (tor)"""
    a,b=al*s*l,ga*r*n;k2=K2(l,n)
    if l+n==0: return [(1.+0j,0),None,None]
    c=tc(t[0],l,s)*tc(t[1],n,r)
    if ty==0: return [(1j*a/k2*c,1),(c,0),(1j*b/k2*c,1)]
    k=math.sqrt(k2);return [(1j*b/k*c,0),None,(-1j*a/k*c,0)]
def load(path):
    """dict (ty,l,n,j)->x"""
    d=np.load(path);Re,L,N,J,p=[float(t) for t in d['p'][2:]];x=d['x'];C={};c=0
    for l in range(int(L)+1):
        for n in range(int(N)+1):
            for ty in (0,1):
                for m in range(int(J)):
                    j=m+2-ty
                    if XZ(ty,l,n,j) and (l/(L+.5))**p+(n/(N+.5))**p+(j/(J+.5))**p<=1: C[(ty,l,n,j)]=x[c];c+=1
    assert c==len(x),(c,len(x));return Re,C
def loadlow(path):
    d=np.load(path);o=[{} for _ in range(4)]
    for k in d.files:
        if k=='mu': continue
        ty,l,n=map(int,k.split('_'))
        for i in range(4):
            for m,v in zip(d[k][0].astype(int),d[k][i+1]):
                if v!=0: o[i][(ty,l,n,int(m)+2-ty)]=v
    return o
def inside(k,cut,p=3): return (k[1]/(cut[0]+.5))**p+(k[2]/(cut[1]+.5))**p+(k[3]/(cut[2]+.5))**p<=1
def fourier(C,F,ab=False,lam=None):
    """V[p+L,q+N,i,Q], dV/dy of the field C; lam: nodes y (adds (y,0,0))"""
    L=max(k[1] for k in C);N=max(k[2] for k in C);Q=F.shape[2];A=np.abs if ab else (lambda z:z);V=np.zeros((2*L+1,2*N+1,3,Q),float if ab else complex);D=np.zeros_like(V);g={}
    for (ty,l,n,j),x in C.items(): g.setdefault((ty,l,n,XZ(ty,l,n,j)),[]).append((j,x))
    for (ty,l,n,t),jx in g.items():
        js=np.array([a for a,_ in jx]);x=A(np.array([b for _,b in jx]));P=[x@A(F[3*ty+c][js]) for c in range(3-ty)]
        for s in ((1,-1) if l else (1,)):
            for r in ((1,-1) if n else (1,)):
                for i,h in enumerate(hat(ty,l,n,t,s,r)):
                    if h: V[L+s*l,N+r*n,i]+=A(h[0])*P[h[1]];D[L+s*l,N+r*n,i]+=A(h[0])*P[h[1]+1]
    if lam is not None: V[L,N,0]+=A(lam);D[L,N,0]+=1
    return V,D

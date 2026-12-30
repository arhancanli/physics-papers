# Test of Theorem 3 for m = 2 (floating point): two pairs = hard-core bosons on the bond lattice (2 L^2 points, spacing 1/sqrt2), centre distances <= b excluded, total momentum 0.
# E = E(4)-E(0)-2 e2 in units of t'; depletion = 1 - n_0/2; checks depletion <= E/(2 eps_1) and depletion < 1/ln(L/(3b)) where this is meaningful; last column: E L^2 ln(L/(3b))/(4 pi)
import sys,math,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
def run(L,b):
    # points (u,v) with u+v odd on the torus of side 2L (doubled coordinates); neighbours (+-1,+-1); relative coordinate of two bonds: u+v even; both sublattices of bonds are reached
    N2=2*L;pts=[(u,v) for u in range(N2) for v in range(N2) if (u+v)%2==0];d=lambda z:min(z,N2-z)
    ok=[p for p in pts if math.hypot(d(p[0]),d(p[1]))/2>b];ix={p:i for i,p in enumerate(ok)};R=[];C=[]
    for p,i in ix.items():
        for a in (1,-1):
            for c in (1,-1):
                j=ix.get(((p[0]+a)%N2,(p[1]+c)%N2))
                if j is not None: R.append(i);C.append(j)
    n=len(ok);H=8*sp.identity(n)-2*sp.csr_matrix((np.ones(len(R)),(R,C)),shape=(n,n))   # two particles: 2 x (4 - hopping)
    w,v=sla.eigsh(H.tocsc(),k=1,sigma=-1e-3,which="LM");f=abs(v[:,0]);n0=f.sum()**2/(len(pts)*(f*f).sum());e1=4*(1-math.cos(math.pi/L));return w[0],1-n0,e1
for b in (2.,11.):
    for L in ((12,24,48,96,160) if b<5 else (48,72,96,140,180)):
        E,dep,e1=run(L,b);lg=math.log(L/(3*b)) if L>3*b else 0
        print("b=%g L=%d E/t'=%.3e depletion %.4f <= E/(2 eps1) = %.4f %s | 1/ln(L/3b) %s | E L^2 ln/(4 pi) %.3f"%(b,L,E,dep,E/(2*e1),"ok" if dep<=E/(2*e1)+1e-9 else "VIOLATED","%.3f"%(1/lg) if lg>0 else "-",E*L*L*lg/(4*math.pi)),flush=True)

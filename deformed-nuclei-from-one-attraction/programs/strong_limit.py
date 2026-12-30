"""Floating-point test of the deep limit on a small nucleus with the same mechanism: 4 fermions of 2 species (s^2 p^2),
H = sum p^2/2 - P^2/8 - g sum exp(-r_ij^2), no well.  Prediction: E(L=2)-E(L=0) -> 6 kap/(2 lam A) = 3/8, next multiplet known.
Diagonalisation in the oscillator basis of frequency Omega = sqrt(2 g lam A), centre of mass held in an oscillator of the same frequency.
usage: python3 -I -B strong_limit.py [NMAX OMEGA...]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import numpy as np, sys, itertools, math, resource
import scipy.sparse.linalg as sl
A=4; NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 4; OM=[float(x) for x in sys.argv[2:]] or [30.,100.,300.,1000.]
NQ=NMAX+2                       # max quanta in one direction = NMAX+1
xg,wg=np.polynomial.hermite.hermgauss(2*NQ+14); 
def hf(x):
    H=[np.ones_like(x)*np.pi**-.25,math.sqrt(2)*x*np.pi**-.25]
    for n in range(2,NQ): H.append(math.sqrt(2/n)*x*H[-1]-math.sqrt((n-1)/n)*H[-2])
    return np.array(H[:NQ])
h=hf(xg)
def tab(mu):    # <ab|exp(-mu (x-y)^2)|cd>
    K=np.exp(-mu*np.subtract.outer(xg,xg)**2)*np.outer(wg,wg); P=np.einsum('ax,cx->acx',h,h).reshape(NQ*NQ,-1)
    return (P@K@P.T).reshape(NQ,NQ,NQ,NQ).transpose(0,2,1,3)
def tabr2(): 
    K=np.subtract.outer(xg,xg)**2*np.outer(wg,wg); P=np.einsum('ax,cx->acx',h,h).reshape(NQ*NQ,-1)
    return (P@K@P.T).reshape(NQ,NQ,NQ,NQ).transpose(0,2,1,3)
orb=[o for N in range(NMAX+2) for o in itertools.product(range(N,-1,-1),repeat=3) if sum(o)==N]
no=len(orb); O=np.array(orb); Nq=O.sum(1)
pairs=[(i,j) for i in range(no) for j in range(i+1,no) if Nq[i]+Nq[j]<=1+NMAX]
E0=2       # quanta of s^2 p^2
par=lambda p:tuple((O[p[0]]+O[p[1]])%2)
dets=[(a,b) for a,p in enumerate(pairs) for b,q in enumerate(pairs) if Nq[list(p)].sum()+Nq[list(q)].sum()<=E0+NMAX and par(p)==par(q)]
n=len(dets); print("orbitals",no,"determinants (parity +++)",n,flush=True)
if n>3000: sys.exit("too large")
idx=lambda T4:T4
def build(T1,one=1.0):
    def v(a,b,c,d): # arrays of orbital indices
        r=1.0
        for k in range(3): r=r*T1[k][O[a,k],O[b,k],O[c,k],O[d,k]]
        return r
    P=np.array(pairs); pa=np.array([d[0] for d in dets]); pb=np.array([d[1] for d in dets])
    i,j=P[:,0],P[:,1]; I,K=np.meshgrid(np.arange(len(P)),np.arange(len(P)),indexing='ij')
    same=v(i[I],j[I],i[K],j[K])-v(i[I],j[I],j[K],i[K])
    H=np.zeros((n,n))
    H+=same[np.ix_(pa,pa)]*(pb[:,None]==pb[None])+same[np.ix_(pb,pb)]*(pa[:,None]==pa[None])
    # up-down
    def trans(p):  # list of (sign, a-index array, c-index array, mask) for one-body transitions pair->pair
        X=P[p]; out=[]
        for r in (0,1):
            for s in (0,1):
                rest=X[:,1-r][:,None]==X[:,1-s][None]
                out.append(((-1)**(r+s),X[:,r],X[:,s],rest))
        return out
    for s1,a,c,m1 in trans(pa):
        for s2,b,d,m2 in trans(pb):
            r,t=np.nonzero(m1&m2)
            H[r,t]+=s1*s2*v(a[r],b[r],c[t],d[t])
    return H
one=np.eye(NQ); t0=np.einsum('ac,bd->abcd',one,one); t2=tabr2()
R2=build([t2,t0,t0])+build([t0,t2,t0])+build([t0,t0,t2])      # sum r_ij^2 (harmonic part)
N=np.array([Nq[list(pairs[a])].sum()+Nq[list(pairs[b])].sum() for a,b in dets]).astype(float)
for Om in OM:
    g=Om*Om/(2*A); mu=1/Om; t=tab(mu)
    # H + g*6 = Omega*(h_full) + g sum[1 - r^2/Om - exp(-r^2/Om)]
    W=g*(6*np.eye(n)-R2/Om-build([t,t,t])); H=np.diag(Om*(N-E0))+W
    w,X=sl.eigsh(H,k=8,which='SA') if n>400 else np.linalg.eigh(H)
    print(f"Omega {Om:8.1f}  g {g:12.1f}  lowest E - g-part - Omega e_A: {np.round(w[:7],5)}  first gap {w[1]-w[0]:.6f}  (limit 0.375)",flush=True)
print("max rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
print("RESULT done")

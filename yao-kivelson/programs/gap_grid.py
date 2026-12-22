"""Vortex-free sector of the Yao-Kivelson model, J=1, J'=x: (c) Pfaffians at the four real momenta, (d) certified gap on a uniform grid, (e) Chern number."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools
from flint import fmpq_poly, fmpq
E=[(a,(a+1)%3,(0,0),0) for a in range(3)]+[(3+a,3+(a+1)%3,(0,0),0) for a in range(3)]+[(0,3+1,(0,-1),1),(1,3+2,(0,0),1),(2,3+0,(-1,0),1)]
def pf(M):
    if not M: return fmpq_poly([1])
    r=fmpq_poly([0])
    for j in range(1,len(M)):
        idx=[i for i in range(len(M)) if i not in(0,j)]; r+=(-1)**(j-1)*M[0][j]*pf([[M[a][b] for b in idx] for a in idx])
    return r
P=fmpq_poly([1])
for k in itertools.product((1,-1),repeat=2):
    M=[[fmpq_poly([0])]*6 for _ in range(6)]
    for i,j,F,q in E: v=fmpq_poly([0,2]) if q else fmpq_poly([2]); v=v*(k[0]**abs(F[0])*k[1]**abs(F[1])); M[i][j]=M[i][j]+v; M[j][i]=M[j][i]-v
    p=pf(M); P*=p; print("(c) e^{ik}=%s Pf = %s"%(k,p))
print("    product =",P,"; sign at x=1/2,1,8/5,2: ",[1 if P(fmpq(*z))>0 else -1 for z in((1,2),(1,1),(8,5),(2,1))])
def h(K,x):
    A=np.zeros(K.shape[:-1]+(6,6),complex)
    for i,j,F,q in E: z=(2*x if q else 2)*np.exp(1j*(K@np.array(F))); A[...,i,j]+=z; A[...,j,i]-=z.conj()
    return 1j*A
n=120; d=2*np.pi/n; k=(np.arange(n)+.5)*d; K=np.stack(np.meshgrid(k,k,indexing='ij'),-1); lo=[]
xs=np.arange(.51,1.6,.02)
for x in xs: g=np.abs(np.linalg.eigvalsh(h(K,x))).min(); lo.append(g-2*(x+.01)*(d/2)-2*.01-1e-9)     # Weyl: ||dh||<=2x max|dk_i| + 2|dx|
print("(d) certified |E| >= %.4f for every k and 0.50<=x<=1.60 (at x=1: %.4f)"%(min(lo),lo[np.argmin(abs(xs-1))]))
for x in (.5,1.,1.6,2.):
    m=60; kk=np.arange(m)*2*np.pi/m; w,V=np.linalg.eigh(h(np.stack(np.meshgrid(kk,kk,indexing='ij'),-1),x)); V=V[...,:3]
    ov=lambda A,B:np.linalg.det(A.conj().swapaxes(-1,-2)@B); a=np.roll(V,-1,0); b=np.roll(V,-1,1); ab=np.roll(a,-1,1)
    F=np.angle(ov(V,a)*ov(a,ab)*ov(ab,b)*ov(b,V)); print("(e) x=%.1f Chern number %.6f, max plaquette phase %.3f"%(x,F.sum()/2/np.pi,abs(F).max()))

# Program 2, three-body part: strength functions, spin algebra, basis |t,(J_t 1/2)I,l;j>, D(0), G(kappa) (written from the statement of inequality (I), without the code of program 1)
import os
for v_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(v_,'1')
import numpy as np, json, sys, resource
from math import factorial as F, sqrt, pi
STR=os.environ.get('STRENGTH') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'data','strength.json') # STRENGTH: only for controls
d=json.load(open(STR)); AL=np.array([float(x) for x in d['alpha']])
FS=1/sqrt(.9)
def cg(j1,m1,j2,m2,J,M): # doubled integers
    if m1+m2!=M or abs(m1)>j1 or abs(m2)>j2 or abs(M)>J or J>j1+j2 or J<abs(j1-j2) or (j1+j2+J)%2: return 0.
    f=lambda n:F(n//2)
    p=sqrt((J+1)*f(J+j1-j2)*f(J-j1+j2)*f(j1+j2-J)/f(j1+j2+J+2))*sqrt(f(J+M)*f(J-M)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2))
    s=0.
    for k in range(0,(j1+j2-J)//2+1):
        a=[2*k,j1+j2-J-2*k,j1-m1-2*k,j2+m2-2*k,J-j2+m1+2*k,J-j1-m2+2*k]
        if min(a)<0: continue
        q=1.
        for z in a: q*=f(z)
        s+=(-1)**k/q
    return p*s
def ylm(L,c,s): # Y_lm(theta,phi=0), s=signed sine (negative means phi=pi); dict (l,m)->array
    P={}; c=np.asarray(c,float); s=np.asarray(s,float)
    for m in range(0,L+1):
        a=np.ones_like(c)*sqrt((2*m+1)/(4*pi)/1.)
        for i in range(1,m+1): a=a*(-s)*sqrt((2*i-1)/(2*i))
        P[m,m]=a
        if m<L: P[m+1,m]=sqrt(2*m+3)*c*a
        for l in range(m+2,L+1): P[l,m]=sqrt((4*l*l-1)/(l*l-m*m))*(c*P[l-1,m]-sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1))*P[l-2,m])
    for (l,m) in list(P):
        if m>0: P[l,-m]=(-1)**m*P[l,m]
    return P
# strength functions: list t -> (S,J,ls,coef[l][a])
TT=[]
for ch in d['channels']:
    for c in ch['c']: TT.append((ch['name'],ch['S'],ch['J'],ch['ls'],[np.array([float(x) for x in y])*FS for y in c]))
NT=len(TT)
TM=[(t,M) for t in range(NT) for M in range(-TT[t][2],TT[t][2]+1)]; NM=len(TM)
SPIN={(0,0):[(0,1,1/sqrt(2)),(1,0,-1/sqrt(2))],(1,1):[(0,0,1.)],(1,0):[(0,1,1/sqrt(2)),(1,0,1/sqrt(2))],(1,-1):[(1,1,1.)]} # index 0=up
FSIGN=-1. # relative sign F/P from i^-l
def gvec(kx,kz): # array[..., tM, s1, s2]
    k2=kx*kx+kz*kz; k=np.sqrt(k2); kk=np.where(k>1e-300,k,1.); Y=ylm(3,np.where(k>1e-300,kz/kk,1.),kx/kk); e=np.exp(-k2[...,None]*AL)
    out=np.zeros(k.shape+(NM,2,2))
    for i,(t,M) in enumerate(TM):
        nm,S,J,ls,co=TT[t]
        for l,c in zip(ls,co):
            rad=k**l*(e@c)*(FSIGN if l==3 else 1.)
            for mS in range(-S,S+1):
                mu=M-mS
                if abs(mu)>l: continue
                q=cg(2*l,2*mu,2*S,2*mS,2*J,2*M)
                if q==0: continue
                for (s1,s2,v) in SPIN[S,mS]: out[...,i,s1,s2]+=q*v*rad*Y[l,mu]
    return out
# G(kappa)
def leg(a,b,n):
    x,w=np.polynomial.legendre.leggauss(n); return (a+b)/2+(b-a)/2*x,(b-a)/2*w
def cells(br,n):
    X,W=zip(*[leg(a,b,n) for a,b in zip(br[:-1],br[1:])]); return np.concatenate(X),np.concatenate(W)
KQ,KW=cells([0,.05,.2,.5,1,1.7,2.5,4,6,9,13,18,25,36],16)
def rads(t): return [KQ**l*(np.exp(-KQ[:,None]**2*AL)@c) for l,c in zip(TT[t][3],TT[t][4])]
RD=[rads(t) for t in range(NT)]
def Gmat(kap2):
    kap2=np.asarray(kap2,float).ravel(); out=np.zeros((len(kap2),NT,NT))
    for t in range(NT):
        for u in range(NT):
            if TT[t][0]==TT[u][0]:
                f=sum(x*y for x,y in zip(RD[t],RD[u]))*KQ**2*KW; out[:,t,u]=(1/(KQ[None,:]**2+kap2[:,None]))@f
    return out
D0=np.eye(NT)-Gmat([1e-18])[0]
assert np.linalg.eigvalsh(D0)[0]>.0243 or os.environ.get('STRENGTH'), 'D(0) is not positive' # then S>=D(0)>0 on every box
# (t,I,nu) basis, doubled
TI=[(t,I2) for t in range(NT) for I2 in ([2*TT[t][2]+1]+([2*TT[t][2]-1] if TT[t][2]>0 else []))]
TIN=[(t,I2,n2) for (t,I2) in TI for n2 in range(-I2,I2+1,2)]; IX={x:i for i,x in enumerate(TIN)}
UI=np.zeros((2*NM,len(TIN)))
for i,(t,M) in enumerate(TM):
    for s in (0,1):
        for (tt,I2,n2) in TIN:
            if tt==t: UI[2*i+s,IX[tt,I2,n2]]=cg(2*TT[t][2],2*M,1,1-2*s,I2,n2)
PAR=lambda t:(-1)**TT[t][1]
def basis(j2,par): return [(t,I2,l) for (t,I2) in TI for l in range(abs(j2-I2)//2,(j2+I2)//2+1) if (-1)**l*PAR(t)==par and abs(j2-I2)<=2*l<=j2+I2]
def Minv(q,a,c): # arrays a (nr), c (nth) -> [nr,nth,NT,NT]
    A,Cc=np.meshgrid(a,c,indexing='ij'); p3=A*A-2*A*Cc*q/3+q*q/9; P2=A*A+4*A*Cc*q/3+4*q*q/9; k2=.75*a*a+2*q*q/3
    w=1+.5*(p3-q*q)/(p3+q*q); Dk=np.eye(NT)-Gmat(k2); S=D0+(P2/(2*k2[:,None]))[...,None,None]*(Dk-D0)[:,None]
    return np.linalg.inv(S)*(4/w)[...,None,None],S,w

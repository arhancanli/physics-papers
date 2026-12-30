# Program 1, three-body part: Clebsch-Gordan numbers, harmonics, pair states, strength functions of data/strength.json divided by sqrt(.9), Gauss rules with weight r^2
# (the environment variable STRENGTH names another file of strengths; it is used only by the controls that must fail)
import numpy as np, sys, os, json, resource, functools; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from numpy.polynomial.legendre import leggauss
from math import sqrt, pi, factorial as F
ST=json.load(open(os.environ.get('STRENGTH') or HERE+'/data/strength.json'))
def grid(n,L): x,w=leggauss(n); x=(x+1)/2; return L*x/(1-x), w/2*L/(1-x)**2
@functools.lru_cache(None)
def cg2(j1,m1,j2,m2,J,M): # all arguments doubled
    if m1+m2!=M or J>j1+j2 or J<abs(j1-j2) or abs(m1)>j1 or abs(m2)>j2 or abs(M)>J or (j1+j2+J)%2 or (j1+m1)%2 or (j2+m2)%2 or (J+M)%2: return 0.
    h=lambda x:x//2; a=(J+1)*F(h(J+j1-j2))*F(h(J-j1+j2))*F(h(j1+j2-J))/F(h(j1+j2+J)+1); b=F(h(J+M))*F(h(J-M))*F(h(j1-m1))*F(h(j1+m1))*F(h(j2-m2))*F(h(j2+m2)); s=0.
    for k in range(h(j1+j2-J)+1):
        d=[k,h(j1+j2-J)-k,h(j1-m1)-k,h(j2+m2)-k,h(J-j2+m1)+k,h(J-j1-m2)+k]
        if min(d)<0: continue
        t=1
        for z in d: t*=F(z)
        s+=(-1)**k/t
    return sqrt(a*b)*s
def ylm(l,m,x): # Y_lm(theta,phi=0), x=cos
    am=abs(m); s=np.sqrt(np.maximum(0,1-x*x)); pmm=np.ones_like(x)
    for i in range(1,am+1): pmm=-pmm*(2*i-1)*s
    p0,p1=pmm,(2*am+1)*x*pmm
    if l==am: p=p0
    else:
        for n in range(am+2,l+1): p0,p1=p1,((2*n-1)*x*p1-(n+am-1)*p0)/(n-am)
        p=p1
    v=sqrt((2*l+1)/(4*pi)*F(l-am)/F(l+am))*p; return v if m>=0 else (-1)**am*v
def Phi(ch,kx,kz): # array [pairstate(i,M), s1, s2, ...]; vectors in the xz plane
    k2=kx*kx+kz*kz; kk=np.sqrt(k2); x=np.where(kk>0,kz/np.maximum(kk,1e-300),1.); sg=np.where(kx>=0,1.,-1.); out=[]
    for c in ch:
        g=[kk**l*np.tensordot(c['c'][n],np.exp(-np.multiply.outer(c['al'],k2)),1) for n,l in enumerate(c['ls'])]
        for M in range(-c['J'],c['J']+1):
            A=np.zeros((2,2)+k2.shape)
            for n,l in enumerate(c['ls']):
                for ms in ((0,) if c['S']==0 else (-1,0,1)):
                    m=M-ms
                    if abs(m)>l: continue
                    v=(1. if c['S']==0 else cg2(2*l,2*m,2,2*ms,2*c['J'],2*M))*g[n]*ylm(l,m,x)*sg**(m%2)
                    if c['S']==0: A[0,1]+=v/sqrt(2); A[1,0]-=v/sqrt(2)
                    elif ms==1: A[0,0]+=v
                    elif ms==-1: A[1,1]+=v
                    else: A[0,1]+=v/sqrt(2); A[1,0]+=v/sqrt(2)
            out.append(A)
    return np.array(out)
# sign (-1)^((l-l0)/2): <k l|V|k' l'> = (2/pi) i^(l'-l) int j_l V j_l' r^2 dr, i.e. the F part of the 3P2-3F2 strength function changes sign in momentum space
def chans(names=None): return [dict(name=c['name'],J=c['J'],S=c['S'],ls=c['ls'],al=np.array([float(a) for a in ST['alpha']]),t=t,c=np.array([[float(v)*(-1)**((l-c['ls'][0])//2)/sqrt(.9) for v in row] for l,row in zip(c['ls'],tt)])) for c in ST['channels'] for t,tt in enumerate(c['c']) if names is None or c['name'] in names]
def rcells(edges,n):
    """Gauss nodes for r^2 dr on every cell"""
    R=[];W=[];C=[]
    for i,(a,b) in enumerate(zip(edges[:-1],edges[1:])):
        x,w=leggauss(n+2); y=a+(b-a)*(x+1)/2; v=w*(b-a)/2*y*y; # Golub-Welsch for weight r^2 by Lanczos on the discrete measure
        Qp=np.zeros(len(y)); q=np.sqrt(v/v.sum()); al=[];be=[]; b0=0.
        for k in range(n):
            z=y*q-b0*Qp; aa=z@q; z-=aa*q; al.append(aa); b0=np.linalg.norm(z); be.append(b0); Qp,q=q,(z/b0 if b0>0 else z)
        e,U=np.linalg.eigh(np.diag(al)+np.diag(be[:n-1],1)+np.diag(be[:n-1],-1)); R+=list(e); W+=list(v.sum()*U[0]**2); C+=[i]*n
    return np.array(R),np.array(W),np.array(C)

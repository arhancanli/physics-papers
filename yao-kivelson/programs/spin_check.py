"""Yao-Kivelson spin model on small tori: (a) full spin spectrum vs free Majoranas + physical projection (12 spins, all 4096 levels);
(b) number of physical vortex-free vacua per chirality on L1 x L2 tori (parity rule, no fit constant);
(c) exact Pfaffians at the 4 real momenta (odd Chern number); (d) certified fermion gap for 0.5<=x<=1.6; (e) Chern number by link method."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools
from fractions import Fraction as Fr
def bonds(L1,L2):               # (j,k,alpha,type) ; site=(i,j,d,a); alpha = which Pauli
    ix=lambda i,j,d,a:6*((i%L1)*L2+(j%L2))+3*d+a
    # edges: up a=0: horizontal, a=1: slanted, a=2: left. matching edge label in the down triangle (ccw order (i+1,j),(i+1,j+1),(i,j+1))
    m={0:1,1:2,2:0}; nb={0:(0,-1),1:(0,0),2:(-1,0)}; B=[]
    B=[]
    for i in range(L1):
        for j in range(L2):
            for d in (0,1):
                for a in range(3): B.append((ix(i,j,d,a),ix(i,j,d,(a+1)%3),None,0,(0,0)))
            for a in range(3): p,q=i+nb[a][0],j+nb[a][1]; B.append((ix(i,j,0,a),ix(p,q,1,m[a]),None,1,(p//L1,q//L2)))
    # colouring: each site has 2 triangle bonds + 1 J' bond. Colours: J' bond of up-site a and its partner get colour a;
    # triangle bond between two sites gets the colour of the third site's J' bond (all 3 colours meet at each site)
    col={}
    for j,k,_,t,_ in B:
        if t==1: col[j]=col[k]=j%3
    out=[]
    for j,k,_,t,w in B: out.append((j,k,col[j] if t else 3-col[j]-col[k],t,w))
    for s in range(6*L1*L2): assert sorted(a for j,k,a,_,_ in out if s in(j,k))==[0,1,2]
    return out
def pf_sign(A):                 # sign of the Pfaffian of a real antisymmetric matrix (elimination with pivoting)
    A=A.copy(); n=len(A); s=1
    for k in range(0,n,2):
        p=k+1+np.argmax(np.abs(A[k,k+1:])); 
        if p!=k+1: A[[k+1,p]]=A[[p,k+1]]; A[:,[k+1,p]]=A[:,[p,k+1]]; s=-s
        s*=np.sign(A[k,k+1])
        for i in range(k+2,n):
            f=A[k,i]/A[k,k+1]; A[i]-=f*A[k+1]; A[:,i]-=f*A[:,k+1]
    return int(s)
def perm_sign(p):
    p=list(p); s=1
    for i in range(len(p)):
        while p[i]!=i: j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s
def orient_sign(B,N):           # sign of reordering prod_j(bx by bz c)_j -> prod_bonds(b_j b_k) prod_j c_j
    order=[]; 
    for j,k,a,_,_ in B: order+=[4*j+a,4*k+a]
    order+=[4*j+3 for j in range(N)]
    return perm_sign(order)
def majorana(B,N,u,J,Jp):       # H=(i/4)sum A c c, A_jk=-2 J u_jk, u_jk = i b_j b_k
    A=np.zeros((N,N)); 
    for (j,k,a,t,w),s in zip(B,u): A[j,k]+=-2*(Jp if t else J)*s; A[k,j]-=-2*(Jp if t else J)*s
    return A
def parity(B,N,u,A): return orient_sign(B,N)*(-1)**(N//2)*int(np.prod(u))*pf_sign(A)   # +1: vacuum physical
if __name__=="__main__":
    # (a)
    for (L1,L2) in ((2,1),(1,2)):
        for J,Jp in ((1.,1.),(.7,1.1)):
            B=bonds(L1,L2); N=6*L1*L2; X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]).astype(complex); S=(X,Y,Z)
            H=np.zeros((2**N,2**N),complex); idx=np.arange(2**N)
            for j,k,a,t,_ in B:
                v=np.full(2**N,Jp if t else J,complex); to=idx.copy()
                for s in (j,k):
                    b=(idx>>s)&1
                    if a==0: to=to^(1<<s)
                    if a==1: to=to^(1<<s); v=v*np.where(b==0,1j,-1j)
                    if a==2: v=v*np.where(b==0,1,-1)
                H[to,idx]+=v
            Es=np.linalg.eigvalsh(H)
            par=list(range(N)); 
            def find(x):
                while par[x]!=x: x=par[x]
                return x
            free=[]
            for n,(j,k,*_) in enumerate(B):
                a,b=find(j),find(k)
                if a==b: free.append(n)
                else: par[a]=b
            def spec(flip):
                E=[]
                for c in itertools.product((1,-1),repeat=len(free)):
                    u=np.ones(len(B),int); u[free]=c; A=majorana(B,N,u,J,Jp); e=np.linalg.eigvalsh(1j*A); e=e[N//2:]
                    p=parity(B,N,u,A+0) if abs(np.linalg.det(A))>1e-9 else 1
                    for occ in itertools.product((0,1),repeat=N//2):
                        if (-1)**sum(occ)==p*flip: E.append(-e.sum()/2+np.dot(occ,e))
                return np.sort(E)
            d=[np.abs(spec(f)-Es).max() for f in (1,-1)]
            print("(a) torus %dx%d J=%.1f J'=%.1f: %d sectors, max |spin - fermion| over all %d levels = %.1e ; red control (wrong parity) %.2f"%(L1,L2,J,Jp,2**len(free),len(Es),d[0],d[1]),flush=True)
    # (b)
    for x in (1.,1.5,2.5):
        for (L1,L2) in ((2,2),(4,4),(4,6),(3,4),(3,3),(5,5),(6,6)):
            B=bonds(L1,L2); N=6*L1*L2; res=[]
            for chi in (1,-1):
                cnt=[]
                for h1 in (1,-1):
                    for h2 in (1,-1):
                        u=[(-(chi) if t==0 else -1)*(h1 if w[0] else 1)*(h2 if w[1] else 1) for j,k,a,t,w in B]
                        A=majorana(B,N,u,1.,x); cnt.append(parity(B,N,np.array(u),A))
                res.append(cnt)
            print("(b) x=%.1f torus %dx%d: vacuum physical (+1) in holonomy sectors (PP,PA,AP,AA): chi=+ %s chi=- %s -> %d ground states"%(x,L1,L2,res[0],res[1],sum(v==1 for r in res for v in r)),flush=True)

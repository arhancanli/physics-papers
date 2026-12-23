# Common functions for slide_lr.py and merging.py: lattice window, energies, linked classes (d/a = 1, m = 3).
import sys, numpy as np
from scipy.special import k0
d,m=1.0,3; rng=np.random.default_rng(int(sys.argv[1])); CNT=int(sys.argv[2]); CTRL=len(sys.argv)>3
j0=m//2; W=60; BOX=26; OFF=(W-BOX)//2
gd=lambda i,j:np.maximum(np.maximum(abs(i),abs(j)),abs(i+j))
I,J=np.meshgrid(np.arange(W),np.arange(W),indexing='ij'); col=(I-J)%3
cr=[(col==p).astype(np.int8) for p in range(3)]
odd=np.arange(1,400,2)
def Vg(s2): return (2/d)*k0(np.multiply.outer(np.sqrt(s2),odd)*np.pi/2/d).sum(-1)
R=np.arange(-W+1,W); a,b=np.meshgrid(R,R,indexing='ij'); s2=(a*a+a*b+b*b).astype(float); s2[W-1,W-1]=1; v=Vg(s2)/Vg(np.array(1.0)); v[W-1,W-1]=0
v[W-1,W-1]=-(v*np.where((a-b)%3==0,1,-.5)).sum()       # v^(K)=0 (window sum; the rest is < 1e-9 for d=1)
def energy(z):
    p=np.argwhere(z); q=z[p[:,0],p[:,1]].astype(float); e=0
    for k in range(len(p)): e+=q[k]*(q*v[p[k,0]-p[:,0]+W-1,p[k,1]-p[:,1]+W-1]).sum()
    return e/2
def roll(n,e): return np.roll(np.roll(n,e[0],0),e[1],1)
D6=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def tau(n): return n+roll(n,(-1,0))+roll(n,(0,-1))-1, n+roll(n,(1,0))+roll(n,(0,1))-1
def bad(n):
    u,w=tau(n); return [((i,j),(i+1,j),(i,j+1),int(u[i,j])) for i,j in np.argwhere(u)]+[((i,j),(i-1,j),(i,j-1),int(w[i,j])) for i,j in np.argwhere(w)]
def link(B,mm):
    if not B: return []
    X=np.array([[t[0],t[1],t[2]] for t in B]); L=len(B); D=np.full((L,L),99)
    for p in range(3):
        for q in range(3): D=np.minimum(D,gd(X[:,p,0][:,None]-X[:,q,0][None],X[:,p,1][:,None]-X[:,q,1][None]))
    A=D<=mm; lab=-np.ones(L,int); c=0
    for s in range(L):
        if lab[s]>=0: continue
        st=[s]; lab[s]=c
        while st:
            for y in np.flatnonzero(A[st.pop()]&(lab<0)): lab[y]=c; st.append(y)
        c+=1
    return lab
def distmap(V):
    P=np.array(sorted(V)); D=np.full((W,W),99)
    for p in P: D=np.minimum(D,gd(I-p[0],J-p[1]))
    return D
def comps(mask):
    lab=np.where(mask,0,-1); c=0
    for s in map(tuple,np.argwhere(mask)):
        if lab[s]: continue
        c+=1; st=[s]; lab[s]=c
        while st:
            x=st.pop()
            for e in D6:
                y=(x[0]+e[0],x[1]+e[1])
                if 0<=y[0]<W and 0<=y[1]<W and lab[y]==0: lab[y]=c; st.append(y)
    return lab,c
def sample():
    n=cr[0].copy()
    for _ in range(rng.integers(0,4)):
        c=rng.integers(OFF+4,OFF+BOX-4,2); r=rng.integers(1,9); s=rng.integers(1,9); M=(gd(I-c[0],J-c[1])<=r)|(gd(I-c[0]-s//2,J-c[1])<=s//2)
        M&=(I>=OFF)&(I<OFF+BOX)&(J>=OFF)&(J<OFF+BOX); n=np.where(M,cr[rng.integers(0,3)],n)
    for _ in range(rng.integers(0,9)):
        x=tuple(rng.integers(OFF,OFF+BOX,2))
        if rng.random()<.4: n[x]^=1
        else:
            e=D6[rng.integers(6)]; y=(x[0]+e[0],x[1]+e[1])
            if OFF<=y[0]<OFF+BOX and OFF<=y[1]<OFF+BOX: n[x],n[y]=n[y],n[x]
    return n
inb=lambda x:OFF<=x[0]<OFF+BOX and OFF<=x[1]<OFF+BOX
def active(n): return [(x,y) for x in map(tuple,np.argwhere(n)) if inb(x) for y in ((x[0]+e[0],x[1]+e[1]) for e in D6) if inb(y) and n[y]==0]

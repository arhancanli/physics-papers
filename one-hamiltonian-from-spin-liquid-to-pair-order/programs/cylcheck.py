# own exact values for the open cylinder of A x B cells used by cylinder.py (finite): sum_S y^|S| |Phi_S|^2, from the vectors (B+)^k|0>/k!
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *
def openfl(nb,rows):
    piv={}
    for m,r in rows:
        while m:
            p=m.bit_length()-1
            if p in piv: m^=piv[p][0]; r^=piv[p][1]
            else: piv[p]=(m,r); break
        else:
            if r: return None
    g=[0]*nb
    for p in sorted(piv):
        m,r=piv[p]; v=r
        for i in range(p):
            if m>>i&1: v^=g[i]
        g[p]=v
    return [1-2*x for x in g]
def cylinder(A,B):
    # cells (i mod A, j = 0..B-1); up triangle a,b,c of cell (i,j); down triangle a(i,j), b(i-1,j), c(i,j-1); nothing below row 0
    S=lambda t,i,j:3*((i%A)+A*j)+t; T=[]
    for j in range(B):
        for i in range(A):
            T.append([S(0,i,j),S(1,i,j),S(2,i,j)]); d=[S(0,i,j),S(1,i-1,j)]+([S(2,i,j-1)] if j else []); T.append(d)
    b=[(x,y,k) for k,t in enumerate(T) for x,y in ([(t[0],t[1]),(t[1],t[2]),(t[2],t[0])] if len(t)==3 else [(t[0],t[1])])]
    return 3*A*B,T,b
for A,B in ((2,2),(3,1)):
    n,T,b=cylinder(A,B); ix={}
    for q,(x,y,k) in enumerate(b): ix[(min(x,y),max(x,y),k)]=q
    f=lambda x,y,k:1<<ix[(min(x,y),max(x,y),k)]; S=lambda t,i,j:3*((i%A)+A*j)+t; up=lambda i,j:2*((i%A)+A*j); dn=lambda i,j:up(i,j)+1
    rows=[]
    for j in range(B):
        for i in range(A):
            rows.append((f(S(0,i,j),S(1,i,j),up(i,j))|f(S(1,i,j),S(2,i,j),up(i,j))|f(S(2,i,j),S(0,i,j),up(i,j)),0))
            if j: rows.append((f(S(0,i,j),S(1,i-1,j),dn(i,j))|f(S(1,i-1,j),S(2,i,j-1),dn(i,j))|f(S(2,i,j-1),S(0,i,j),dn(i,j)),0))
    # hexagons: between row j and j+1: bonds ab.. : up(i,j): b-c ; down(i+1,j): a-b ; up(i+1,j): c-a ; down(i+1,j+1): c-a ; up(i,j+1): a-b ; down(i,j+1)... found by closing the ring
    import itertools
    for j in range(B-1):
        for i in range(A):
            ring=[S(1,i,j),S(2,i,j),S(0,i,j+1),S(1,i,j+1),S(2,i+1,j),S(0,i+1,j)]; m=0; ok=True
            for x,y in zip(ring,ring[1:]+ring[:1]):
                h=[q for (u,v,k),q in ix.items() if (u,v)==(min(x,y),max(x,y))]
                if len(h)!=1: ok=False;break
                m|=1<<h[0]
            if ok: rows.append((m,1))
            else: print('   ring not simple',A,B,i,j,ring)
    g0=openfl(len(b),rows)
    for tw in (0,1):
        g=list(g0)
        if tw:       # second homology class: flip bonds of b(A-1) in the down triangles at a(0)
            for (u,v,k),q in ix.items():
                if k%2==1 and (k//2)%A==0 and (S(1,A-1,k//2//A) in (u,v)): g[q]=-g[q]
        bb=[(x,y,g[q]) for q,(x,y,k) in enumerate(b)]; c,v=np.zeros(1,np.int64),np.ones(1); W=[1.0]
        for k in range(1,n//2+1):
            c,v=addpairs(c,v,bb,n); v=v/k; W.append(float(v@v))
        val=sum(w*.7**(n-2*k) for k,w in enumerate(W))
        if (A,B,tw)==(2,2,1): assert abs(val-282.9702287052011)<1e-9; print('cylcheck.py passed: agrees with cylinder.py test')
        print('cells',A,'x',B,'class',tw,'W_k',[round(w,6) for w in W],{y:sum(w*y**(n-2*k) for k,w in enumerate(W)) for y in (.7,.3)})

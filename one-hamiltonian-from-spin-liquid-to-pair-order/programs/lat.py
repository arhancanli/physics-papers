# kagome lattice as steps of the triangular lattice; written from the statements only
import numpy as np, resource, sys
U=[(1,0),(0,1),(-1,1)]
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: print('STOP memory',m); sys.exit(3)
    return m
class Lat:
    # canon: function point -> canonical id, pts: list of representatives
    def __init__(s,canon,pts):
        s.c=canon; s.pts=pts; pid={canon(p):i for i,p in enumerate(pts)}; s.pid=pid
        P=lambda p: pid[canon(p)]
        S=lambda d,p: 3*P(p)+d
        s.n=3*len(pts); s.tri=[]; s.ver=[]
        add=lambda p,q:(p[0]+q[0],p[1]+q[1])
        for p in pts:
            a=add(p,U[0]); b=add(p,U[1]); c=add(a,U[1])
            s.tri.append([S(0,p),S(2,a),S(1,p)]); s.ver.append([P(p),P(a),P(b)])
            s.tri.append([S(1,a),S(0,b),S(2,a)]); s.ver.append([P(a),P(c),P(b)])
        # bond (t,i): sites i -> i+1 of triangle t, meeting at vertex i+1
        s.bonds=[(t,i,s.tri[t][i],s.tri[t][(i+1)%3],s.ver[t][(i+1)%3]) for t in range(len(s.tri)) for i in range(3)]
    def flux(s,hexval=1):
        nb=len(s.bonds); rows=[]
        for t in range(len(s.tri)): rows.append((sum(1<<(3*t+i) for i in range(3)),0))
        for q in range(len(s.pts)): rows.append((sum(1<<j for j,b in enumerate(s.bonds) if b[4]==q),hexval))
        piv={}
        for m,r in rows:
            for p,(mm,rr) in piv.items():
                if m>>p&1: m^=mm; r^=rr
            if m==0:
                if r: return None
                continue
            p=m.bit_length()-1
            for k in list(piv):
                mm,rr=piv[k]
                if mm>>p&1: piv[k]=(mm^m,rr^r)
            piv[p]=(m,r)
        g=np.ones(nb,int)
        for p,(m,r) in piv.items():
            if r: g[p]=-1
        return g
    def star(s,q): return [t for t in range(len(s.tri)) if q in s.ver[t]]
def small(Lx,Ly): return Lat(lambda p:(p[0]%Lx,p[1]%Ly),[(x,y) for x in range(Lx) for y in range(Ly)])
def tiles(a,b):
    can=lambda p:((2*p[0]+p[1])%(3*a),(p[1]-p[0])%(3*b)); d={}
    for x in range(3*a*b*2):
        for y in range(3*a*b*2):
            d.setdefault(can((x,y)),(x,y))
            if len(d)==3*a*b: return Lat(can,list(d.values()))
def pop(a):
    a=np.asarray(a).astype(np.uint64); return np.bitwise_count(a).astype(np.int64)
def addpairs(code,val,bonds,n):
    # bonds: list (x,y,g); code = up | dn<<n ; site order = index order
    low=(1<<n)-1; C=[];W=[]
    occ=(code&low)|(code>>n)
    for x,y,g in bonds:
        if x>y: x,y=y,x
        m=((occ>>x)&1==0)&((occ>>y)&1==0)
        btw=((1<<y)-1)&~((1<<(x+1))-1)
        sg=1-2*(pop(occ[m]&btw)&1); v=val[m]*sg*g/np.sqrt(2); c=code[m]
        C+= [c|(1<<x)|(1<<(y+n)), c|(1<<y)|(1<<(x+n))]; W+=[v,-v]
    C=np.concatenate(C); W=np.concatenate(W)
    u,inv=np.unique(C,return_inverse=True); w=np.bincount(inv,W,len(u)); k=np.abs(w)>1e-13
    return u[k],w[k]
def addone(code,val,x,sp,n):
    low=(1<<n)-1; occ=(code&low)|(code>>n); m=(occ>>x)&1==0
    sg=1-2*(pop(occ[m]&((1<<x)-1))&1); return code[m]|(1<<(x+(n if sp else 0))), val[m]*sg

"""Library of program C and of the second programs; shares no code with programs A and B. Star lattice and honeycomb lattice on general tori.
Cells p=(p1,p2). Triangle (p1,p2,d): d=0 up (corners p,p+a1,p+a2), d=1 down (corners p+a1,p+a1+a2,p+a2).
Outer bond (q,c), c=0,1,2 = colour 1,2,3, q = cell of its up triangle; its down triangle is q-a2, q-a1, q."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools, math
S3=math.sqrt(3)
DN=[(0,-1),(-1,0),(0,0)]                       # cell shift from the up to the down triangle for colour 1,2,3
CCW=[(0,2),(2,1),(1,0)]                        # counterclockwise colour order 1,3,2 in every triangle
def centre3(t): return (3*t[0]+1+t[2],3*t[1]+1+t[2])          # 3 x lattice coordinates of the centre
def xy(p): return np.array([p[0]+p[1]/2,p[1]*S3/2])
def cxy(t): c=centre3(t); return xy((c[0]/3,c[1]/3))
def midb(q,c): return (cxy((*q,0))+cxy((q[0]+DN[c][0],q[1]+DN[c][1],1)))/2
def edges_at(p): return [((p[0],p[1]),0),((p[0]-1,p[1]),0),((p[0],p[1]),1),((p[0],p[1]-1),1),((p[0]-1,p[1]),2),((p[0],p[1]-1),2)]
def tris_at(p): a,b=p; return [(a,b,0),(a-1,b,0),(a,b-1,0),(a-1,b,1),(a-1,b-1,1),(a,b-1,1)]
class Torus:
    """periods u1=(a,0), u2=(b,c); cell (p1,p2) -> representative 0<=p2<c, 0<=p1<a and winding (m,n)"""
    def __init__(s,a,b,c):
        s.a,s.b,s.c=a,b,c; s.n=a*c; s.cells=[(i,j) for j in range(c) for i in range(a)]; s.ix={p:k for k,p in enumerate(s.cells)}
    def red(s,p):
        n=p[1]//s.c; i=p[0]-n*s.b; m=i//s.a; return s.ix[(i-m*s.a,p[1]-n*s.c)],m,n
    def gauge(s,chi,v):
        """chi[cell,d], v[cell] -> s_b[cell,colour] (None if the product constraint fails)"""
        N=s.n; piv={}
        for k,p in enumerate(s.cells):
            row=0
            for q,c in edges_at(p): row^=1<<(3*s.red(q)[0]+c)
            r=v[k]
            for t in tris_at(p): r*=chi[s.red(t[:2])[0],t[2]]
            row|=(1<<(3*N)) if r<0 else 0
            for pb,pr in piv.items():
                if row>>pb&1: row^=pr
            low=row&((1<<(3*N))-1)
            if low==0:
                if row: return None
                continue
            pb=low.bit_length()-1
            for q in list(piv):
                if piv[q]>>pb&1: piv[q]^=row
            piv[pb]=row
        out=np.ones(3*N)
        for pb,pr in piv.items():
            if pr>>(3*N)&1: out[pb]=-1
        return out.reshape(N,3)
    def flux(s,chi,sb):
        return np.array([np.prod([sb[s.red(q)[0],c] for q,c in edges_at(p)])*np.prod([chi[s.red(t[:2])[0],t[2]] for t in tris_at(p)]) for p in s.cells])
    def star(s,chi,sb,x):
        """parts H[(m,n)] of the Hermitian Bloch matrix h=iA; site index 6*cell+3*d+colour"""
        H={}
        def add(i,j,w,val):
            H.setdefault(w,np.zeros((6*s.n,6*s.n),complex))[i,j]+=1j*val; H.setdefault((-w[0],-w[1]),np.zeros((6*s.n,6*s.n),complex))[j,i]+=-1j*val
        for k,p in enumerate(s.cells):
            for d in (0,1):
                for a,b in CCW: add(6*k+3*d+a,6*k+3*d+b,(0,0),2*chi[k,d])
            for c in range(3):
                l,m,n=s.red((p[0]+DN[c][0],p[1]+DN[c][1])); add(6*k+c,6*l+3+c,(m,n),2*x*sb[k,c])
        return H
    def honey(s,sb,kap):
        """Eq. (Ahc): A=2s (up,down), A_jl=-2 kap eps(alpha,gamma,beta) s s for j-k-l"""
        H={}; 
        def add(i,j,w,val): H.setdefault(w,np.zeros((2*s.n,2*s.n),complex))[i,j]+=1j*val
        lev=lambda a,b:1 if (a,b) in ((0,1),(1,2),(2,0)) else -1            # eps_{alpha gamma beta} with beta the third colour
        nb={}
        for k,p in enumerate(s.cells):
            for c in range(3):
                l,m,n=s.red((p[0]+DN[c][0],p[1]+DN[c][1])); nb[(2*k,c)]=(2*l+1,m,n,sb[k,c]); nb[(2*l+1,c)]=(2*k,-m,-n,sb[k,c])
        for (j,a),(k,m,n,sg) in nb.items():
            add(j,k,(m,n),2*sg*(1 if j%2==0 else -1))
            if kap:
                for g in range(3):
                    if g!=a: l,m2,n2,s2=nb[(k,g)]; add(j,l,(m+m2,n+n2),-2*kap*lev(a,g)*sg*s2)
        s.nb=nb; return H
def bloch(H,t1,t2):
    M=0
    for (m,n),B in H.items(): M=M+np.exp(1j*(m*np.asarray(t1)+n*np.asarray(t2)))[...,None,None]*B
    return M
def refl(p,fam,c):
    a,b=p
    if fam==0: return (a+b-c,2*c-b)
    if fam==1: return (2*c-a,b+a-c)
    s=a+b-c; return (a-s,b-s)
def fold(p,ell=3):
    """p in 3 x lattice coordinates; fold into the chamber p1>=0,p2>=0,p1+p2<=ell"""
    L=3*ell
    for _ in range(200):
        if p[1]<0: p=refl(p,0,0)
        elif p[0]<0: p=refl(p,1,0)
        elif p[0]+p[1]>L: p=refl(p,2,L)
        else: return p
    raise ValueError
TRI=[(i,j,0) for i in range(3) for j in range(3-i)]+[(i,j,1) for i in range(2) for j in range(2-i)]
def folded(chi9,v,T,ell=3,tri=TRI,pin=(3,3)):
    look={centre3(t):chi9[k] for k,t in enumerate(tri)}
    chi=np.array([[look[fold(centre3((*p,d)),ell)] for d in (0,1)] for p in T.cells])
    vv=np.array([v if pin is not None and fold((3*p[0],3*p[1]),ell)==pin else 1 for p in T.cells]); return chi,vv
INNER=[(a,b) for a in range(9) for b in range(9) if a<b and abs(np.hypot(*(cxy(TRI[a])-cxy(TRI[b])))-1/S3)<1e-9]
def group_perms():
    """the six symmetries of the side-3 chamber as permutations of TRI"""
    P=set()
    gens=[lambda c:(c[1],c[0]),lambda c:(9-c[0]-c[1],c[0])]
    idx={centre3(t):k for k,t in enumerate(TRI)}; g=[tuple(idx[f(centre3(t))] for t in TRI) for f in gens]; P={tuple(range(9))}
    while True:
        Q=P|{tuple(h[k] for k in p) for p in P for h in g}
        if Q==P: return sorted(P)
        P=Q
PERM=group_perms()
def canon(ch,v): return max(tuple(s*ch[k] for k in p) for p in PERM for s in (1,-1))+(v,)

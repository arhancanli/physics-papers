"""Program B, written separately from Program A (no shared code). Exact arithmetic, no eigenvalues, no k-space.
 Pattern made in the plane by reflecting CARTESIAN coordinates; hopping matrix A with integer entries (+-q for J, +-p for J', x=p/q).
 Moments mu_m = (1/#sites) tr (iA)^(2m) on a torus whose shortest non-contractible loop is longer than 2m = exact infinite-lattice walk counts.
 With |y| <= P(y^2) (upper) and |y| >= Q(y^2) (lower) on [0,M], M>=||iA||, polynomials with rational coefficients checked by ball arithmetic:
   energy per triangle = -(1/4)*3*2*avg|y|/q ;  eps = s^2*(e_pattern - e_uniform) >= s^2*(3/2)(sum Q_m mu_m(unif) - sum P_m mu_m(pattern))/q."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, json, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from flint import arb, arb_poly, ctx, fmpq
ctx.prec=400
R3=3**.5
cart=lambda i,j:(i+j/2,j*R3/2)
def foldxy(x,y,s):                      # reflect in the three walls of the triangle (0,0),(s,0),(s/2,s*R3/2)
    for _ in range(400):
        if y<-1e-9: y=-y; continue
        d=(R3*x-y)/2                    # signed distance to the wall through (0,0) at 60 degrees (inside: d>0)
        if d<-1e-9: x-=2*d*R3/2; y+=2*d/2; continue
        d=(R3*(s-x)-y)/2                # wall through (s,0) at 120 degrees
        if d<-1e-9: x+=2*d*R3/2; y+=2*d/2; continue
        return round(x,6),round(y,6)
    raise RuntimeError
def lattice(s,flips,cutbond,n,p,q):
    """torus = n x n copies of the reflection group's cell; sites = (triangle centre, edge midpoint)"""
    v1=np.array(cart(2*s,-s))*n; v2=np.array(cart(-s,2*s))*n; B=np.linalg.inv(np.array([v1,v2]))
    key=lambda x,y:tuple(int(round(c*3600*n*s))%(3600*n*s) for c in (np.array([x,y])@B))
    tri={}                              # key(centre)->(centre, orientation)
    r=3*s*n+2
    for i in range(-r,r):
        for j in range(-r,r):
            for up in (1,0):
                c=cart(i+1/3,j+1/3) if up else cart(i+2/3,j+2/3)
                f=np.array(c)@B
                if -1e-9<=f[0]<1-1e-9 and -1e-9<=f[1]<1-1e-9: tri[key(*c)]=(c,up)
    assert len(tri)==6*s*s*n*n
    idx={k:t for t,k in enumerate(tri)}; N=3*len(tri); nb=[[] for _ in range(N)]
    off=[(0,-R3/6),(1/4,R3/12),(-1/4,R3/12)]       # edge midpoints of an up triangle, counterclockwise
    fold_c={}
    for k,(c,up) in tri.items():
        t=idx[k]; f=foldxy(*c,s); chi=-1 if any(abs(f[0]-a)+abs(f[1]-b)<1e-4 for a,b in flips) else 1
        fold_c[t]=f
        for a in range(3):              # inside the triangle: +q chi counterclockwise
            u,v=3*t+a,3*t+(a+1)%3; nb[u].append((v,q*chi)); nb[v].append((u,-q*chi))
            if up:                      # J' bond to the mirror-image triangle across this edge
                mx,my=c[0]+off[a][0],c[1]+off[a][1]; d=(2*mx-c[0],2*my-c[1]); t2=idx[key(*d)]
                assert tri[key(*d)][1]==0
                # in the down triangle the edge midpoints are at -off, counterclockwise order kept
                e=[g for g in range(3) if abs(d[0]-off[g][0]-mx)+abs(d[1]-off[g][1]-my)<1e-6][0]
                g=foldxy(mx,my,s); sg=-1 if cutbond and abs(g[0]-cutbond[0])+abs(g[1]-cutbond[1])<1e-4 else 1
                nb[3*t+a].append((3*t2+e,p*sg)); nb[3*t2+e].append((3*t+a,-p*sg))
    assert all(len(z)==3 for z in nb)
    base=[t for t in idx.values() if True]
    return nb,fold_c
def moments(s,flips,cut,p,q,m):
    n=1
    while 8*s*n<=2*m: n+=1              # every non-contractible loop has at least 8 s n steps
    nb,fold=lattice(s,flips,cut,n,p,q); N=len(nb)
    # one representative triangle per folded position (the s^2 triangles of a chamber)
    rep={}
    for t,f in fold.items(): rep.setdefault(f,t)
    assert len(rep)==s*s
    I=np.array([[z[0] for z in r] for r in nb]); Wt=np.array([[z[1] for z in r] for r in nb],dtype=object)
    v=np.zeros((N,3*s*s),dtype=object); 
    for c,t in enumerate(rep.values()):
        for a in range(3): v[3*t+a,3*c+a]=1
    mu=[Fr(1)]
    for _ in range(m):
        v=Wt[:,0,None]*v[I[:,0]]+Wt[:,1,None]*v[I[:,1]]+Wt[:,2,None]*v[I[:,2]]
        mu.append(Fr(int((v*v).sum()),3*s*s))
    return mu                            # mu[j] = average of y^(2j)
def poly_bound(mu,M,sign):
    """polynomial P in t=(y/M)^2, deg m: sign=+1: P>=sqrt t, minimise the average; sign=-1: P<=sqrt t, maximise. returns rational coefficients, bound"""
    m=len(mu)-1; mt=[float(mu[j]/M**(2*j)) for j in range(m+1)]
    from numpy.polynomial import chebyshev as Ch
    th=(1-np.cos(np.linspace(0,np.pi,40*m)))/2; y=np.unique(np.concatenate([th,th**2,np.linspace(0,.15,300)])); t=y*y
    T=Ch.chebvander(2*t-1,m); C2=[Ch.Chebyshev.basis(k,domain=[0,1]).convert(kind=np.polynomial.Polynomial).coef for k in range(m+1)]
    # moments in the Chebyshev basis computed exactly
    TP=[[Fr(1)],[Fr(-1),Fr(2)]]
    for k in range(2,m+1):
        a=[Fr(0)]*(k+1)
        for i,c in enumerate(TP[-1]): a[i]+=-2*c; a[i+1]+=4*c
        for i,c in enumerate(TP[-2]): a[i]-=c
        TP.append(a)
    mx=[mu[j]/M**(2*j) for j in range(m+1)]; cm=[sum(c*mx[i] for i,c in enumerate(TP[k])) for k in range(m+1)]
    res=linprog([sign*float(c) for c in cm],A_ub=-sign*T,b_ub=-sign*y,bounds=[(-4,4)]*(m+1),method='highs')
    assert res.status==0,res.message
    a=[Fr(int(round(v*2**40)),2**40) for v in res.x]
    P=[sum(a[k]*TP[k][i] for k in range(i,m+1)) for i in range(m+1)]
    # margin: find delta with sign*(P(y^2)-y)+delta>=0 on [0,1], proved by ball arithmetic with subdivision
    co=[Fr(0)]*(2*m+1)
    for i in range(m+1): co[2*i]=sign*P[i]
    co[1]-=sign
    yy=np.linspace(0,1,40001); ap=np.array([float(v) for v in a]); viol=max(0,(-sign*(Ch.chebval(2*yy*yy-1,ap)-yy)).max())
    delta=Fr(int(viol*1.05*10**7)+20,10**7); co[0]+=delta      # guessed on a grid, proved below
    F=arb_poly([arb(fmpq(c.numerator,c.denominator)) for c in co])
    stack=[(Fr(k,256),Fr(k+1,256)) for k in range(256)]; cnt=0
    while stack:                      # exact Taylor shift to the midpoint, then value - sum |c_j| r^j > 0
        a0,b0=stack.pop(); cnt+=1; assert cnt<60000,"polynomial inequality not proved"
        mid=(a0+b0)/2; r=arb(fmpq((b0-a0).numerator,2*(b0-a0).denominator)); G=F(arb_poly([arb(fmpq(mid.numerator,mid.denominator)),arb(1)]))
        tail=arb(0); 
        for k in range(G.degree(),0,-1): tail=(tail+abs(G[k]))*r
        if not (G[0]-tail>0): stack+=[(a0,mid),(mid,b0)]
    P[0]+=sign*delta
    return P,sum(P[i]*mx[i] for i in range(m+1)),(cnt,float(delta))
if __name__=="__main__":
    p,q,m=map(int,sys.argv[1:4]); M=Fr(17321,10000)*q+p      # ||iA|| <= sqrt3 q + p (triangle ring with flux +-pi/2: 0,+-sqrt3; plus a perfect matching)
    C=lambda i,j,up:cart(i+1/3,j+1/3) if up else cart(i+2/3,j+2/3)
    pats={"corner":(2,[C(0,0,1)],None),"centre":(2,[C(0,0,0)],None),"twocorners":(2,[C(0,0,1),C(1,0,1)],None),"vortex":(3,[],cart(1,.5)),
          "RED uniform (must give eps<=0)":(2,[],None)}
    mu0=moments(1,[],None,p,q,m); Q,low,c0=poly_bound(mu0,M,-1); print("x=%d/%d deg %d in y^2; uniform: avg|y| >= %.6f (%s boxes,margin); mu1..3 ="%(p,q,m,float(low*M),c0),[str(z) for z in mu0[1:4]],flush=True)
    for name,(s,fl,cut) in pats.items():
        mu=moments(s,fl,cut,p,q,m); P,upb,c1=poly_bound(mu,M,1); eps=Fr(3,2)*s*s*(low-upb)*M/q
        print("%-32s eps_P >= %.5f  first moment differing from uniform: 2m=%s"%(name,float(eps),next((2*i for i in range(m+1) if mu[i]!=mu0[i]),None)),flush=True)

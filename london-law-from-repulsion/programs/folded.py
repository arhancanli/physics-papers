# Test of Theorem 3. The folded crystal: two copies of the crystal (front, back) in the depths 1..n-1, joined by single layers at the depths 0 and n.
# geometry: builds the body from positions in space and compares it, bond by bond and face by face, with the torus (integers, exact).
# pairs:    each cell replaced by its two lowest states (spin 1/2, energies in units of lambda^2 J_0), one lateral direction of 4 cells, n = 2, half filling,
#           vacuum on both sides; the field on ALL faces is found by minimisation from a random start.  Floating point, no part of a proof.
import sys, itertools, resource, numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize
def peak():
    p=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024)
    if p>280: sys.exit("STOP: memory %.0f MB"%p)
    return p
def geometry(n=3,L=6,unit=20,rho=4,fold=True):
    half=unit//2                       # all lengths in units of 1/20 of the distance of two cells; side of a cell rho = 1/5
    def pos(c):                        # c = (sheet, d, x2, x3)
        s,d,y,z=c; o=half if s=='back' else 0
        return np.array([d*unit,y*unit+o,z*unit+o])
    cells=[(s,d,y,z) for s,ds in (('surface',(0,n)),('front',range(1,n)),('back',range(1,n))) for d in ds for y in range(L) for z in range(L)]
    corner=[np.array(u)*rho for u in itertools.product((0,1),repeat=3)]
    per=np.array([10**9,L*unit,L*unit]); key=lambda r: (int(r[0]),int(r[1]%per[1]),int(r[2]%per[2]))
    sites={}
    for c in cells:
        for j,u in enumerate(corner):
            k=key(pos(c)+u)
            if k in sites: return "two sites at the same place"
            sites[k]=(c,j)
    sheet=lambda s,d: 'surface' if d in (0,n) else s
    def step(c,m,s='front'):           # neighbour in direction m; into the body along the sheet s
        t,d,y,z=c
        if m==1: return (sheet(s,d+1),d+1,y,z)
        return (t,d,(y+1)%L,z) if m==2 else (t,d,y,(z+1)%L)
    bonds=[(c,step(c,m),m,c[0]) for c in cells for m in (2,3)]
    for s in ('front','back') if fold else ('front',):
        bonds+=[((sheet(s,d),d,y,z),(sheet(s,d+1),d+1,y,z),1,s) for d in range(n) for y in range(L) for z in range(L)]
    def vec(a,b):                      # shortest vector in space from cell a to cell b
        v=pos(b)-pos(a)
        for i in (1,2): v[i]=(v[i]+half)%(L*unit)-half
        return v
    deg={c:0 for c in cells}
    for a,b,_,_ in bonds: deg[a]+=1; deg[b]+=1
    hit=0                              # does the line of a hop run through a site of a third cell?
    S=np.array(list(sites)); own=[sites[tuple(r)] for r in S.tolist()]
    for a,b,_,_ in bonds:
        if a[2] or a[3]: continue      # all others are translates
        v=vec(a,b)
        for u in corner:
            w=S-(pos(a)+u); w[:,1]=(w[:,1]+L*half)%(L*unit)-L*half; w[:,2]=(w[:,2]+L*half)%(L*unit)-L*half
            on=(np.abs(np.cross(w,v)).sum(1)==0)&(w@v>0)&(w@v<v@v); hit+=sum(own[i][0] not in (a,b) for i in np.nonzero(on)[0])
    tor=lambda c: ((-c[1])%(2*n) if c[0]=='back' else c[1],c[2],c[3])
    tb=set()
    for a,b,_,_ in bonds: tb.add(frozenset((tor(a),tor(b))))
    want={frozenset((x,tuple((x[i]+(i==m))%(2*n if i==0 else L) for i in range(3)))) for x in itertools.product(range(2*n),range(L),range(L)) for m in range(3)}
    ok=len(tb)==len(bonds) and tb==want
    parity=all(sum(tor(c))%2==(c[1]+c[2]+c[3])%2 for c in cells)
    flux={}                            # uniform field H e_3: flux / H through p x j = third component of (first side) x (second side)
    for s in ('front','back') if fold else ('front',):
        for d in range(n):
            a,b=(sheet(s,d),d,0,0),(sheet(s,d+1),d+1,0,0); v=vec(a,b)
            f12=int(np.cross(v,[0,unit,0])[2]); f13=int(np.cross(v,[0,0,unit])[2])
            i=tor(a)[0] if s=='front' else tor(b)[0]      # the square between the torus layers i and i+1
            flux[i]=((1 if s=='front' else -1)*f12/unit**2,f13/unit**2)
    return len(cells),sorted(set(deg.values())),hit,ok,parity,[flux[i] for i in sorted(flux)]
class Body:
    """n = 2: torus layers 0 (surface), 1 (front), 2 (surface), 3 (back), 4 cells in direction 2; vacuum layers v0, v2 outside."""
    def __init__(s,al,shift=0.):
        M=4; N=16; idx=lambda i,y:(i%4)*M+y%M
        st=np.array([c for c in range(1<<N) if bin(c).count('1')==N//2]); num=np.full(1<<N,-1); num[st]=np.arange(len(st)); s.dim=len(st)
        up=((st[:,None]>>np.arange(N))&1)-.5
        b2=[(idx(i,y),idx(i,y+1)) for i in range(4) for y in range(M)]; b1=[(idx(i,y),idx(i+1,y)) for i in range(4) for y in range(M)]
        s.b=b2+b1
        d=np.zeros(s.dim); s.rc=[]
        for k,(x,y) in enumerate(s.b):
            w=np.nonzero((up[:,x]<0)&(up[:,y]>0))[0]; s.rc.append((num[st[w]^(1<<x)^(1<<y)],w))
            d+=al*up[:,x]*up[:,y]
        d+=shift*sum((-1)**(i+y)*up[:,idx(i,y)] for i in range(4) for y in range(M)); s.diag=d; s.v=None
        s.R=np.concatenate([np.r_[r,c] for r,c in s.rc]+[np.arange(s.dim)]); s.C=np.concatenate([np.r_[c,r] for r,c in s.rc]+[np.arange(s.dim)])
    def e(s,A):                        # lowest energy and its gradient; pairs feel 2A
        dat=[]
        for k,(r,c) in enumerate(s.rc):
            z=-.5*np.exp(2j*A[k]); dat+=[np.full(len(r),z),np.full(len(r),np.conj(z))]
        h=sp.csr_matrix((np.concatenate(dat+[s.diag]),(s.R,s.C)),shape=(s.dim,s.dim))
        w,v=eigsh(h,k=1,which='SA',v0=s.v,tol=1e-11); v=v[:,0]; s.v=v
        return w[0],np.array([2*np.imag(np.exp(2j*A[k])*np.vdot(v[r],v[c])) for k,(r,c) in enumerate(s.rc)])
# unknowns: 16 phases of direction 2 and 16 of direction 1 in the body, then 4+4 in direction 2 in v0, v2 and 4+4 on the bonds 0-v0, 2-v2
def curls():
    F=np.zeros((24,48)); a2=lambda i,y:(i%4)*4+y%4; a1=lambda i,y:16+(i%4)*4+y%4; f=0
    for i in range(4):                 # body, orientation of the torus (direction 1 = i, direction 2)
        for y in range(4): F[f,a1(i,y)]+=1; F[f,a2(i+1,y)]+=1; F[f,a1(i,y+1)]-=1; F[f,a2(i,y)]-=1; f+=1
    for k,(lay,sg) in enumerate(((0,-1),(2,1))):   # vacuum, orientation of space: direction 1 = depth
        for y in range(4): F[f,40+4*k+y]+=1; F[f,32+4*k+y]+=1; F[f,40+4*k+(y+1)%4]-=1; F[f,a2(lay,y)]-=1; F[f]*=sg; f+=1
    return F
def run(name,al=.8266,shift=0.,mu=.5,H=.1,wrong=False,start=1):
    B=Body(al,shift); F=curls(); h=np.r_[[H]*8,[H if wrong else -H]*8,[H]*8]       # 0-1, 1-2: front; 2-3, 3-0: back; vacuum
    e0=B.e(np.zeros(32))[0]; G0=e0+(h[:16]**2).sum()/2/mu
    def g(X):
        e,d=B.e(X[:32]); r=F@X-h; q=F.T@r/mu; q[:32]+=d
        return e+r@r/2/mu-G0,q
    X0=np.random.default_rng(start).normal(size=48)*.05
    m=minimize(g,X0,jac=True,method='L-BFGS-B',options=dict(maxiter=400,ftol=1e-15,gtol=1e-9)); b=F@m.x
    t=.02; u=np.r_[np.full(16,t),np.zeros(16)]; rho=2*(B.e(u)[0]-e0)/t**2/16                 # stiffness against a uniform phase
    f=F[:16,:16].copy(); K=f.T@f/mu+rho*np.eye(16); J=f.T@h[:16]/mu; lon=.5*J@np.linalg.solve(K,J); Dl=(h[:16]@(f@np.linalg.solve(K,J)))/(4*H*H*4)
    D=(h[:16]@b[:16])/(4*H*H*4)
    print("%-44s H=%.2f mu=%.1f stiffness %.4f gain/H^2 %.4f (London %.4f) D %.4f (London %.4f, no electrons 1) largest |b_front-b_back|/H %.1e, |b-H|/H outside %.1e"%(
        name,H,mu,rho,-m.fun/H**2,lon/H**2,D,Dl,max(np.abs(b[:4]+b[12:16]).max(),np.abs(b[4:8]+b[8:12]).max())/H,np.abs(b[16:]-H).max()/H),flush=True); peak()
if __name__=='__main__':
    print("cells, bonds per cell, hops through a foreign site, same graph as the torus, same colours, (flux of a uniform field)/H through (1,2) and (1,3) faces, torus layers 0..2n-1")
    print("folded crystal n=3:",geometry())
    print("folded crystal n=2, L=4:",geometry(n=2,L=4))
    print("control: back copy not joined:",geometry(fold=False))
    for H in (.2,.1,.05,.02): run("folded crystal",H=H)
    run("folded crystal, other start",H=.1,start=7); run("folded crystal",mu=2.,H=.1)
    run("control: density wave al=6",al=6.); run("control: detuned by 4",shift=4.)
    run("control: back faces not turned (h=+H)",wrong=True)
    print("peak %.0f MB"%peak())

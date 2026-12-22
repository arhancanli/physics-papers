"""Second program for the exact solution. Kitaev honeycomb model on the torus of cells G=(Z/L1)x(Z/L2) (or Z/N with e1=1,e2=s).
H=-sum(Jz szsz + Jx sxsx + Jy sysy).  sigma^a = i b^a c, D=b^x b^y b^z c=1, u=i b_a b_b (a black, b white),
H = i sum M_ab c_a c_b, M=J u, ground energy -tr|M|, a fermion costs 2*(singular value).
Physical parity: prod_j D_j = 1, the sign of the reordering of all Majoranas is COMPUTED as a permutation sign."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[v]="4"
import sys, itertools, numpy as np
import scipy.sparse as sp, scipy.sparse.linalg as sla
from mpmath import mp, mpf, cos as mcos, sin as msin, sqrt as msqrt, pi as mpi
rng=np.random.default_rng(7)

class Torus:
    def __init__(s,L1,L2,skew=None):
        if skew is None:
            s.cells=[(i,j) for i in range(L1) for j in range(L2)]
            ix={c:k for k,c in enumerate(s.cells)}
            s.e1=[ix[((i+1)%L1,j)] for i,j in s.cells]; s.e2=[ix[(i,(j+1)%L2)] for i,j in s.cells]
        else:
            s.cells=list(range(L1)); s.e1=[(i+1)%L1 for i in s.cells]; s.e2=[(i+skew)%L1 for i in s.cells]
        s.N=len(s.cells); s.L1=L1; s.L2=L2
        N=s.N
        # links (alpha, black cell, white cell): z, x, y
        s.links=[(2,x,x) for x in range(N)]+[(0,x,s.e1[x]) for x in range(N)]+[(1,x,s.e2[x]) for x in range(N)]
        s.sgn=s.permsign()
    def permsign(s):
        # spins: black x -> x, white x -> N+x ; Majorana label 4*spin+{0,1,2 (b), 3 (c)}
        N=s.N; target=[]
        for a,x,y in s.links: target+= [4*x+a, 4*(N+y)+a]
        for m in range(N): target+=[4*m+3, 4*(N+m)+3]
        # sign of the permutation 'target' relative to 0,1,2,...
        seen=[False]*len(target); sg=1
        for i in range(len(target)):
            if seen[i]: continue
            j=i; l=0
            while not seen[j]: seen[j]=True; j=target[j]; l+=1
            if l%2==0: sg=-sg
        return sg
    def M(s,J,u):
        m=np.zeros((s.N,s.N))
        for (a,x,y),j,uu in zip(s.links,J,u): m[x,y]+=j*uu
        return m
    def sector(s,J,u,reverse=False):
        """returns (vacuum energy, singular values ascending, parity needed: 0 even number of fermions, 1 odd)"""
        m=s.M(J,u); sv=np.linalg.svd(m,compute_uv=False)[::-1]
        d=np.sign(np.linalg.det(m)) if s.N<60 else np.linalg.slogdet(m)[0]
        val=s.sgn*np.prod(u)*d*(-1)**s.N
        need=0 if val>0 else 1
        if reverse: need=1-need
        return -sv.sum(),sv,need
    def lowest(s,J,u,reverse=False):
        e,sv,need=s.sector(J,u,reverse); return (e+(2*sv[0] if need else 0),need,e,2*sv[0])
    def W(s,u):
        """flux through hexagon x : product of u over its six links (z-links of x+e1, x+e2 included)"""
        N=s.N; w=[]
        for x in range(N):
            a,b=s.e1[x],s.e2[x]
            w.append(int(round(u[N+x]*u[a]*u[2*N+a]*u[N+b]*u[b]*u[2*N+x])))
        return np.array(w)

def spinH(T,J):
    n=2*T.N; dim=1<<n; st=np.arange(dim); H=sp.csr_matrix((dim,dim))
    for (a,x,y),j in zip(T.links,J):
        p,q=x,T.N+y; f=(1<<p)|(1<<q); zz=(1-2*((st>>p)&1))*(1-2*((st>>q)&1))
        if a==2: H=H+sp.diags(-j*zz.astype(float))
        elif a==0: H=H+sp.csr_matrix((np.full(dim,-j),(st^f,st)),shape=(dim,dim))
        else: H=H+sp.csr_matrix((j*zz.astype(float),(st^f,st)),shape=(dim,dim))   # sy sy = -zz * flip
    return H

def spectrum_ff(T,J,reverse=False):
    N=T.N
    # spanning tree by union-find; the remaining N+1 links are free
    par=list(range(2*N))
    def f(i):
        while par[i]!=i: i=par[i]
        return i
    free=[]
    for k,(a,x,y) in enumerate(T.links):
        p,q=f(x),f(N+y)
        if p!=q: par[p]=q
        else: free.append(k)
    assert len(free)==N+1
    out=[]; occ=np.array(list(itertools.product((0,1),repeat=N))); par_=occ.sum(1)%2
    for bits in itertools.product((1,-1),repeat=N+1):
        u=np.ones(3*N); u[free]=bits
        e,sv,need=T.sector(J,u,reverse)
        out.append(e+2*(occ[par_==need]@sv))
    return np.sort(np.concatenate(out))

def part1():
    print("PART 1  full spectra: spins against free fermions with projection, random link couplings")
    for name,T in (("Z/4 s=2",Torus(4,1,2)),("Z/5 s=2",Torus(5,1,2)),("2x3",Torus(2,3)),("Z/6 s=2",Torus(6,1,2)),("1x5",Torus(1,5))):
        J=rng.normal(size=3*T.N)
        ed=np.linalg.eigvalsh(spinH(T,J).toarray())
        a=spectrum_ff(T,J); b=spectrum_ff(T,J,True)
        print(f"  {name:8s} cells {T.N} levels {len(ed)}: max diff {abs(ed-a).max():.1e} ; parity reversed {abs(ed-b).max():.3f} (must be large)")
    T=Torus(3,3); lam=0.1; J=np.r_[np.ones(9),lam*np.ones(18)]
    H=spinH(T,J); ed=np.sort(sla.eigsh(H,k=6,which="SA",tol=1e-12)[0])
    ff=spectrum_ff(T,J)[:6]; fr=spectrum_ff(T,J,True)[:6]
    print("  3x3 lam=.1 lowest, spins   ",np.round(ed,9)); print("  3x3 lam=.1 lowest, fermions",np.round(ff,9)); print("  3x3 parity reversed        ",np.round(fr,9))

def gauge(T,h1,h2,p0=None,d=(0,0)):
    """u with holonomies h1,h2 and, if d!=0, vortices at p0 and p0+d"""
    N=T.N; u=np.ones(3*N); ix={c:k for k,c in enumerate(T.cells)}
    for k,(i,j) in enumerate(T.cells):
        if i==T.L1-1 and h1<0: u[N+k]*=-1
        if j==T.L2-1 and h2<0: u[2*N+k]*=-1
    if d!=(0,0):
        i,j=0,0
        for _ in range(d[0]):     # move the vortex from (i,j) to (i+1,j): flip the y-link at cell (i+1,j)
            i=(i+1)%T.L1; u[2*N+ix[(i,j)]]*=-1
        for _ in range(d[1]):     # (i,j)->(i,j+1): flip the x-link at cell (i,j+1)
            j=(j+1)%T.L2; u[N+ix[(i,j)]]*=-1
    return u

def torus_table(L1,L2,lam,ax=1.,ay=1.,verbose=True,reverse=False):
    T=Torus(L1,L2); N=T.N; J=np.r_[np.ones(N),lam*ax*np.ones(N),lam*ay*np.ones(N)]
    unit=ax**2*ay**2*lam**4
    vac=[]; one=[]
    for h in itertools.product((1,-1),repeat=2):
        u=gauge(T,*h); assert (T.W(u)==1).all()
        e,need,e0,f=T.lowest(J,u,reverse); vac.append((e,need,h,e0,f))
    E0=min(v[0] for v in vac)
    zero=[v for v in vac if v[1]==0]; split=(max(v[0] for v in zero)-min(v[0] for v in zero)) if zero else float("nan")
    ferm=min([v[0] for v in vac if v[1]==1]+[v[3]+v[4]+2*0+2*0+v[4] if v[1]==0 else 9e9 for v in vac])-E0
    pairs={}
    for d in itertools.product(range(L1),range(L2)):
        if d==(0,0): continue
        r=[T.lowest(J,gauge(T,h1,h2,(0,0),d),reverse) for h1 in (1,-1) for h2 in (1,-1)]
        w=T.W(gauge(T,1,1,(0,0),d)); assert (w==-1).sum()==2
        pairs[d]=(min(x[0] for x in r)-E0, sum(1 for x in r if x[1]==0))
    lowpair=min(pairs.items(),key=lambda t:t[1][0])
    far=(L1//2,L2//2) if (L1//2+L2//2)%2==0 or L1%2 or L2%2 else (L1//2,L2//2-1)
    cnt=sorted(set((( (d[0]+d[1])%2),v[1]) for d,v in pairs.items()))
    res=dict(L=(L1,L2),lam=lam,E0=E0,count=len(zero),split=split,ferm=ferm,near=pairs[(1,L2-1)][0]/unit,adj=pairs[(1,0)][0]/unit,
             diag=pairs[(1,1)][0]/unit,far=pairs[far][0]/unit,min=lowpair[1][0]/unit,mind=lowpair[0],cnt=cnt,unit=unit)
    if verbose:
        print(f"  {L1}x{L2} lam={lam:<5} a=({ax},{ay}) vac.sectors {len(zero)} split/lam^4 {split/unit:9.2e} fermion {ferm:.4f} | pair/lam^4: z-adjacent {res['near']:.4f} x/y-adjacent {res['adj']:.5g} (1,1) {res['diag']:.4f} far {res['far']:.4f} min {res['min']:.4f} at {res['mind']} | bound .0703 | allowed (parity of d, sectors) {cnt}")
    return res

def split_mp(L,lam,ax=1,ay=1):
    """vacuum energies of the four holonomies in momentum space, 60 digits; h=-1 is antiperiodic"""
    mp.dps=60; out={}
    for h1 in (0,1):
        for h2 in (0,1):
            e=mpf(0)
            for a in range(L):
                for b in range(L):
                    k=mpi*(2*a+h1)/L; q=mpi*(2*b+h2)/L
                    re=1+mpf(lam)*(ax*mcos(k)+ay*mcos(q)); im=mpf(lam)*(ax*msin(k)+ay*msin(q)); e-=msqrt(re*re+im*im)
            out[(1-2*h1,1-2*h2)]=e
    return out

if __name__=="__main__":
  for w in sys.argv[1:] or ("1","2"):
    if w=="1": part1()
    if w=="2":
        print("PART 2  tori, lowest energies in units of ax^2 ay^2 lam^4 above the lowest state (leading order: pair = 1/4)")
        for lam in ("0.05","0.1","0.2"):
            for L in (5,6,7,8,9,10,12): torus_table(L,L,float(lam))
        print("  rectangular and unequal couplings, both signs")
        for L1,L2 in ((5,6),(7,8)): torus_table(L1,L2,0.1)
        for a in ((1,.7),(1,-.7),(-1,-1),(1,.2),(1,.05)):
            for L in (7,8): torus_table(L,L,0.1,*a)
        print("  red control: parity rule reversed")
        for L in (7,8): torus_table(L,L,0.1,reverse=True)
        print("  splitting of the allowed vacua, 60 digits; allowed holonomies from the parity rule")
        for lam in ("0.05","0.1","0.2"):
            for L in (5,6,7,8,9,10,12,15,16,20):
                T=Torus(L,L); J=np.r_[np.ones(L*L),float(lam)*np.ones(2*L*L)]
                ok=[h for h in itertools.product((1,-1),repeat=2) if T.sector(J,gauge(T,*h))[2]==0]
                e=split_mp(L,lam); v=[e[h] for h in ok]; s=max(v)-min(v)
                print(f"    lam={lam} L={L:2d} allowed {ok} split {mp.nstr(s,5)} split/lam^4 {mp.nstr(s/mpf(lam)**4,4)} split/(L lam^L) {mp.nstr(s/(L*mpf(lam)**L),5)}")

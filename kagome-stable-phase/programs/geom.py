# exact counts for the terms of H (integers; ranks modulo two primes)
import itertools, resource
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
def tri(p,d): return frozenset([p,add(p,U[d%6]),add(p,U[(d+1)%6])])
def tile(p): return [tri(p,d) for d in range(6)]
def edges(t): t=sorted(t); return [frozenset(e) for e in itertools.combinations(t,2)]
c=(-1,2); r=(1,1)      # column direction u1+u2, row direction u0+u1
F=set(); 
for i in (0,1):
    for j in (0,1): F|=set(tile((i*r[0]+j*c[0],i*r[1]+j*c[1])))
cnt={}
for t in F:
    for e in edges(t): cnt[e]=cnt.get(e,0)+1
sites=set(cnt); legs=[e for e in cnt if cnt[e]==1]
pts={p for t in F for p in t}
inner=[p for p in pts if all(tri(p,d) in F for d in range(6))]
print("triangles",len(F),"sites",len(sites),"legs",len(legs),"inner hexagons",len(inner),"cycles",len(sites)-len(legs)-len(F)+1)
def typ(e):
    a,b=sorted(e); v=(b[0]-a[0],b[1]-a[1]); return {(1,0):0,(0,1):1,(1,-1):2,(-1,1):2}[v]
T=[0,0,0]
for e in sites: T[typ(e)]+=1
print("terms that contain a given site, by type of site",T,"sum",sum(T))
sh=lambda e,z:frozenset(add(p,z) for p in e)
R=range(-12,13); nb=[z for z in itertools.product(R,R) if z!=(0,0) and any(sh(e,z) in sites for e in sites)]
print("terms that share a site with a given term: g =",len(nb),"largest |coordinate|",max(max(abs(a),abs(b)) for a,b in nb))
# overlap in the sense of non-commuting is contained in this set. colouring by a sublattice (a,0),(b,d)
S=set(nb); best=None
for idx in range(1,80):
    for d in [x for x in range(1,idx+1) if idx%x==0]:
        a=idx//d
        for b in range(a):
            if not any(((y%d==0) and ((x-b*(y//d))%a==0)) for x,y in S): best=(idx,a,b,d); break
        if best: break
    if best: break
print("classes of terms without common site: L0 <=",best)
# tile window of each translate: tiles are points x = y mod 3, coordinates (m,n): p = m*r + n*c
def tileof(t):
    for p in t:
        if (p[0]-p[1])%3==0: 
            x,y=p; n=(y-x)//3; m=x+n; assert (m-n,m+2*n)==p; return (m,n)
for z in [(0,0),(1,0),(0,1)]:
    W={tileof(frozenset(add(p,z) for p in t)) for t in F}; M=[w[0] for w in W]; N=[w[1] for w in W]
    print("translate by",z,"class",(z[0]-z[1])%3,"tiles met",len(W),"window columns",max(M)-min(M)+1,"rows",max(N)-min(N)+1)
# ranks: tile with label (0,0) on one ring step (unpaired spin there), all labels of the six legs
import numpy as np
def rank(M,p):
    M=M%p; r=0; rows,cols=M.shape
    for c0 in range(cols):
        piv=np.nonzero(M[r:,c0])[0]
        if len(piv)==0: continue
        k=r+piv[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c0]),-1,p)%p
        o=np.nonzero(M[:,c0])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c0],M[r]))%p; r+=1
        if r==rows: break
    return r
def V(hole):   # columns = labels of 6 legs, rows = spins of 5 or 6 ring steps and 6 legs; singlets (12)-(21), unnormalised
    n=5 if hole else 6; ring=n; cols=[]
    for lab in itertools.product(range(3),repeat=6):
        vec={}
        # sides[i] in {0,1}: ring step i used by triangle i (0) or i+1 (1); triangle i has ring steps i-1 and i and leg i
        for side in itertools.product((0,1),repeat=n):
            ok=True; pairs=[]
            for i in range(6):
                use=[]
                if hole and i==0: a=None
                else:
                    j=i-1 if i>0 else 5; a=j if (side[j]==1) else None
                b=None
                if not(hole and i==5): b=i if side[i]==0 else None
                if a is not None: use.append(a)
                if b is not None: use.append(b)
                if lab[i]==0: use.append(100+i)
                if len(use)%2: ok=False; break
                if use:
                    x,y=use
                    if a is not None and y>=100: x,y=y,x   # fixed cyclic order: (in,out),(out,leg),(leg,in)
                    pairs.append((x,y))
            if not ok: continue
            for sg in itertools.product((0,1),repeat=len(pairs)):
                sp={100+i:lab[i]-1 for i in range(6) if lab[i]}; s=1
                for (x,y),q in zip(pairs,sg): sp[x]=q; sp[y]=1-q; s*=1-2*q
                key=0
                for k in list(range(ring))+[100+i for i in range(6)]: key=2*key+sp[k]
                vec[key]=vec.get(key,0)+s
        cols.append(vec)
    nz=[k for k,v in enumerate(cols) if any(v.values())]; M=np.zeros((2**(ring+6),len(nz)),dtype=np.int64)
    for q,k in enumerate(nz):
        for a,b in cols[k].items(): M[a,q]=b
    return M
for hole in (False,True):
    M=V(hole); print("tile, unpaired spin on a ring step" if hole else "tile without defect","labels",M.shape[1],"rank mod p",[rank(M.copy(),p) for p in (1000003,998244353 if False else 1000033)])
print("RESULT geom done; MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

# exact (integers). (1) One tile, six legs: for each pattern b of legs used inside (1) or outside (0) the signed sum of coverings with that pattern, spins of the outside legs removed.
#   variants: plain; flux at the centre (vison); unpaired spin on a spoke; both. Every vector v_b of the right parity must be non-zero.
# (2) the map on all labels: number of labels, rank modulo two primes, null vector of the tile with flux.
# (3) tori of a x b tiles: patterns "which tile uses the step between two tiles", even number of used legs at each tile; classes under reversal of the triangles of neighbouring tiles.
import itertools, sys, numpy as np
def rank(M,p):
    M=np.array(M,dtype=np.int64)%p; r=0
    for c in range(M.shape[1]):
        q=np.nonzero(M[r:,c])[0]
        if len(q)==0: continue
        k=r+q[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p; o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%p; r+=1
        if r==M.shape[0]: break
    return r
def coverings(hole,flux):
    """triangles 0..5 round the centre; spoke i lies between triangle i and i+1; leg i belongs to triangle i; anticlockwise order in triangle i: spoke i-1, leg i, spoke i.
    yields (pattern b, sign, list of ordered singlets); names: ('s',i), ('l',i)"""
    for side in itertools.product((0,1),repeat=6):              # spoke i used by triangle i (0) or i+1 (1)
        if hole and side[5]==1: continue                        # spoke 5 unpaired: side has no meaning, count once
        use=[[] for _ in range(6)]
        for i in range(6):
            if hole and i==5: continue
            use[(i+side[i])%6].append(('s',i))
        for b in itertools.product((0,1),repeat=6):
            if any((len(use[i])+b[i])%2 for i in range(6)): continue
            pairs=[]
            for i in range(6):
                have=set(use[i])|({('l',i)} if b[i] else set()); cyc=[('s',(i-1)%6),('l',i),('s',i)]
                if len(have)==2:
                    j=[x not in have for x in cyc].index(True); pairs.append((cyc[(j+1)%3],cyc[(j+2)%3]))
            # flux: path from the centre through spoke 0; sign -1 if spoke 0 is used on its left (triangle 1)
            yield b,(-1 if flux and side[0]==1 else 1),pairs
def vectors(hole,flux):
    v={}
    for b,sg,pairs in coverings(hole,flux):
        d=v.setdefault(b,{})
        for q in itertools.product((0,1),repeat=len(pairs)):
            k=tuple(sorted([(x,z) for (x,_),z in zip(pairs,q)]+[(y,1-z) for (_,y),z in zip(pairs,q)])); s=sg
            for z in q: s*=1-2*z
            d[k]=d.get(k,0)+s
    return v
bad=0
for name,hole,flux in (("plain",0,0),("flux at the centre",0,1),("unpaired spin on a spoke",1,0),("unpaired spin and flux",1,1)):
    if name=="unpaired spin and flux":   # the path may not use the free spoke 5: it uses spoke 0
        pass
    v=vectors(hole,flux); nz={b:sum(x*x for x in d.values()) for b,d in v.items()}; zero=[b for b,x in nz.items() if x==0]
    par={sum(b)%2 for b in v}; bad+=len(zero)+(len(v)!=32)
    rows={}; cols=[]
    for b,d in v.items():
        out=[i for i in range(6) if not b[i]]
        for s in itertools.product((0,1),repeat=len(out)):
            c={}
            for k,x in d.items():
                if x: c[rows.setdefault((k,tuple(zip(out,s))) if 0 else tuple(sorted(list(k)+[(('l',i),z) for i,z in zip(out,s)])),len(rows))]=x
            cols.append((b,s,c))
    M=np.zeros((len(rows),len(cols)),dtype=np.int64)
    for j,(_,_,c) in enumerate(cols):
        for i,x in c.items(): M[i,j]=x
    rk=[rank(M,p) for p in (1000003,1000033)]
    print(f"tile, {name}: patterns {len(v)}, parity of used legs {par}, smallest |v_b|^2 = {min(nz.values())}, zero vectors {len(zero)}; labels {len(cols)}, rank {rk}")
    if rk[0]==len(cols)-1:
        G=(M.T@M).astype(float); w,U=np.linalg.eigh(G); x=U[:,0]; x=x/np.min(np.abs(x[np.abs(x)>1e-6])); xi=np.rint(x).astype(np.int64)
        print("  null vector exact:",not (M@xi).any(),"; entries",len(np.nonzero(xi)[0]),"; values",sorted(set(xi[xi!=0].tolist())),"; outside legs in it",sorted({6-sum(cols[j][0]) for j in np.nonzero(xi)[0]}))
# (3)
def torus(a,b):
    V=[(m,n) for m in range(a) for n in range(b)]; ix={}
    def e(p,d): q=((p[0]+d[0])%a,(p[1]+d[1])%b); return ix.setdefault((p,q),len(ix)),p,q
    E=[e(p,d) for p in V for d in ((1,0),(0,1),(1,-1))]; ne=len(E); multi=len({frozenset((p,q)) for _,p,q in E})!=ne
    look={}
    for i,p,q in E: look[p,q]=look[q,p]=i
    inc=[0]*len(V); vi={p:i for i,p in enumerate(V)}
    for i,p,q in E: inc[vi[p]]^=1<<i; inc[vi[q]]^=1<<i
    def reduce(rows):
        piv={}
        for r in rows:
            while r:
                h=r.bit_length()-1
                if h in piv: r^=piv[h]
                else: piv[h]=r; break
        return piv
    cyc=ne-len(reduce(inc))                                       # dimension of the cycle space
    tri=[]
    for (m,n) in V:
        A,B,C,D=(m,n),((m+1)%a,n),(m,(n+1)%b),((m+1)%a,(n+1)%b)
        tri+=[1<<look[A,B]|1<<look[A,C]|1<<look[B,C],1<<look[D,B]|1<<look[D,C]|1<<look[B,C]]
    assert all(bin(t&s).count('1')%2==0 for t in tri for s in inc)
    bd=len(reduce(tri))
    # start: edge i used by its first tile; need the number of used legs even everywhere: solve sum over reversed edges at p = parity of out-degree(3 each) 
    rhs=[1]*len(V); aug=[inc[i]<<1|rhs[i] for i in range(len(V))]; piv={}; ok=True
    for r in aug:
        while r>1:
            h=r.bit_length()-1
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
        if r==1: ok=False
    # 3 x 3 window: nine different tiles, and neighbours in the window only by plane adjacency
    W=[(m,n) for m in range(3) for n in range(3)]; D={(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}
    emb=all(((p,q) in look)==((q[0]-p[0],q[1]-p[1]) in D) for p in W for q in W if p!=q)
    return ok,cyc-bd,emb and not multi
for a in range(4,9):
    for b in range(4,9):
        ok,h,emb=torus(a,b); good=(ok==(a*b%2==0)) and h==2 and emb; bad+=not good
        if not good or (a,b) in ((4,4),(4,5),(5,5),(8,8)): print(f"torus {a} x {b}: a pattern exists {ok}, classes 2^{h}, 3 x 3 window embedded {emb}")
print("RESULT flags","PASS" if bad==0 else f"FAIL {bad}","(tori 4..8 x 4..8)")

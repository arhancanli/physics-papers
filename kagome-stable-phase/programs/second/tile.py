# second program set, written separately: one tile (six triangles round a point), signs of a vison at the centre, holes, half tiles.
# amplitudes by enumeration of the six triangle states; singlets +-1 (unnormalised), rank by exact modular elimination and singular values.
import itertools, numpy as np
P=1000003
TS=[((0,0,0),1)]+[(tuple([(s,3-s,0),(0,s,3-s),(3-s,0,s)][c]), 1 if s==1 else -1) for c in range(3) for s in (1,2)]  # (back,outer,front) cyclic singlets
def rank(M):
    M=M.copy()%P; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if nz.size==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),P-2,P)%P
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%P; r+=1
        if r==M.shape[0]: break
    return r
def chain(m,closed_ring,sign_at=None,hole=None,cut=(),endpar=None):
    """m triangles in a row; ring: spoke i joins front of i to back of i+1 (mod m). sign_at: spoke whose use in the triangle before it gives -1."""
    rows={}; ent={}
    nj=m if closed_ring else m-1
    for pick in itertools.product(TS,repeat=m):
        a=1; key=[]; ok=True
        for _,c in pick: a*=c
        for i in range(nj):
            f=pick[i][0][2]; b=pick[(i+1)%m][0][0]
            if i==hole:
                if f or b: ok=False;break
                continue
            if i in cut: key.append((f,b)); continue
            if (f==0)==(b==0): ok=False;break
            key.append(f or b)
            if i==sign_at and f: a=-a
        if not ok: continue
        if not closed_ring:
            e=(pick[0][0][0],pick[-1][0][2]); key.append(e)
            if endpar is not None and ((e[0]!=0)+(e[1]!=0))%2!=endpar: continue
        own=[x[1] for x,_ in pick]
        # outer leg: label 0 -> spin = own label (nonzero); label s -> own label 0, spin s
        ch=[[(0,o)] if o else [(1,1),(2,2)] for o in own]
        for z in itertools.product(*ch):
            lab=tuple(q[0] for q in z); k=(tuple(key),tuple(q[1] for q in z))
            r=rows.setdefault(k,len(rows)); ent[(r,lab)]=ent.get((r,lab),0)+a
    labs=sorted({l for (_,l),v in ent.items() if v}); ix={l:i for i,l in enumerate(labs)}
    M=np.zeros((len(rows),len(labs)),dtype=np.int64)
    for (r,l),v in ent.items():
        if v: M[r,ix[l]]=v
    return M,labs
def rep(name,M):
    s=np.linalg.svd(M.astype(float),compute_uv=False); print(f"{name}: labels that occur {M.shape[1]}, rank {rank(M)}, least/greatest singular value {s[-1]:.4f} {s[0]:.3f}")
M0,L0=chain(6,True); rep("tile",M0)
M1,L1=chain(6,True,sign_at=0); rep("tile with a vison at its centre",M1); print("  same labels as without:",L0==L1)
M,_=chain(6,True,hole=0); rep("tile with an unpaired spin on a spoke",M)
M,_=chain(6,True,sign_at=2,hole=0); rep("tile with both",M)
M,_=chain(6,True,cut=(0,)); rep("tile, one spoke cut (free ends)",M)
for ep in (None,0,1):
    M,_=chain(3,False,endpar=ep); rep(f"half tile, two spokes uncut, own ends on l closed, parity of ends {ep}",M)
    M,_=chain(3,False,cut=(0,),endpar=ep); rep(f"half tile, one spoke cut, parity of ends {ep}",M)
print("RESULT tile done")

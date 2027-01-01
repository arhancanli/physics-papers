# exact ranks (integers mod a prime: full column rank mod p implies full rank over Q)
# (R') one tile with empty spokes S and empty legs E: the coverings with given labels of the other legs are linearly independent
# (J) three triangles round a point, ends e1 (fixed class: zero / non-zero) and e2 (free), cut: the form is positive on all 27 outer labels
from kag import *
import numpy as np
P=1000003
def rank(M):
    M=M.copy()%P; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        q=r+nz[0]; M[[r,q]]=M[[q,r]]; M[r]=M[r]*pow(int(M[r,c]),P-2,P)%P
        o=M[:,c].copy(); o[r]=0; w=np.nonzero(o)[0]; M[w]=(M[w]-np.outer(o[w],M[r]))%P; r+=1
        if r==M.shape[0]: break
    return r
def tri(a,b,c):   # own labels, anticlockwise a,b,c ; integer singlet
    if (a,b,c)==(0,0,0): return 1
    for x,y,z in((a,b,c),(b,c,a),(c,a,b)):
        if z==0 and x and y: return (x==1 and y==2)-(x==2 and y==1)
    return 0
def tile(S,E):
    """triangle i has spoke i, leg i, spoke i+1 (anticlockwise: spoke i, leg i, spoke i+1)"""
    legs=[i for i in range(6) if i not in E]; sp=[i for i in range(6) if i not in S]
    cols={}
    # enumerate: each leg used inside(1)/outside(0), each spoke used in triangle i (right) or i-1
    for use in itertools.product((0,1),repeat=len(legs)):
        ins=[l for l,u in zip(legs,use) if u]
        for side in itertools.product((0,1),repeat=len(sp)):
            cnt=[[] for _ in range(6)]
            for s,d in zip(sp,side): cnt[s if d==0 else (s-1)%6].append(('s',s,d))
            for l in ins: cnt[l].append(('l',l,0))
            if any(len(c) not in(0,2) for c in cnt): continue
            dim=[]
            for c in cnt:
                if c:
                    o={('s',0):0,('l',0):1,('s',1):2}; c=sorted(c,key=lambda z:o[(z[0],z[2])])
                    x,y=c; 
                    if o[(x[0],x[2])]==0 and o[(y[0],y[2])]==2: x,y=y,x
                    dim.append((x[:2],y[:2]))
            out=[l for l in legs if l not in ins]
            for sgn in itertools.product((0,1),repeat=len(out)):
                key=(tuple(ins),sgn); fix={('l',l):s for l,s in zip(out,sgn)}
                v=cols.setdefault(key,{})
                for b in itertools.product((0,1),repeat=len(dim)):
                    f=dict(fix);z=1
                    for (x,y),t in zip(dim,b): f[x]=t;f[y]=1-t;z*=1-2*t
                    w=tuple(sorted(f.items())); v[w]=v.get(w,0)+z
    rows={};
    for v in cols.values():
        for w in v: rows.setdefault(w,len(rows))
    M=np.zeros((len(cols),max(1,len(rows))),dtype=np.int64)
    for i,v in enumerate(cols.values()):
        for w,z in v.items(): M[i,rows[w]]=z
    g=M@M.T
    return len(cols),rank(g) if len(cols) else 0
rot=lambda S,r:tuple(sorted((x+r)%6 for x in S))
bad=0;n=0;mx=0;tot=0
subs=[c for k in range(7) for c in itertools.combinations(range(6),k)]
for S in subs:
    if min(rot(S,r) for r in range(6))!=S: continue
    for E in subs:
        c,r=tile(S,E); n+=1; mx=max(mx,c); tot+=c
        if S==() and E==(): print("vacancy-free tile: labels",c,"rank",r,flush=True)
        if c!=r: bad+=1; print("NOT injective: empty spokes",S,"empty legs",E,c,r)
print("tiles checked (spokes up to rotation)",n,"largest",mx,"columns",tot,"not injective",bad,flush=True)
# junction
def half(cls,signed=False):
    lab=list(itertools.product(range(3),repeat=3)); vec={m:{} for m in lab}
    for e1 in range(3):
        if (e1!=0)!=cls: continue
        for e2 in range(3):
            for m in lab:
                for p1,p2,q1,q2 in itertools.product(range(3),repeat=4):
                    # spoke p joins t1,t2 ; q joins t2,t3 ; used exactly once
                    if (p1!=0)==(p2!=0) or (q1!=0)==(q2!=0): continue
                    o=[];own=[]
                    for mi in m: own.append(mi)
                    pass
                    for w in itertools.product(range(3),repeat=3):   # own inner label of the outer sites
                        if any((a!=0)==(b!=0) for a,b in zip(w,m)): continue
                        z=tri(e1,w[0],p1)*tri(p2,w[1],q1)*tri(q2,w[2],e2)
                        if z:
                            k=(e1,e2,p1+p2,q1+q2)+tuple(a+b for a,b in zip(w,m)); vec[m][k]=vec[m].get(k,0)+z
    ks={}
    for v in vec.values():
        for k in v: ks.setdefault(k,len(ks))
    M=np.zeros((27,len(ks)),dtype=np.int64)
    for i,m in enumerate(lab):
        for k,z in vec[m].items(): M[i,ks[k]]=z
    return rank(M@M.T)
print("junction of three triangles: rank of the form on 27 labels, end label zero:",half(False)," non-zero:",half(True))
print("peak MB",peak())

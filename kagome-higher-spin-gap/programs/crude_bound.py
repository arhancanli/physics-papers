# crude_bound.py : cruder bound of f for the patch of three hexagons, all d >= d1, from the norms of the strand operators (no matrices).
# T_X = max over leg patterns a of the average over the 8 coverings with these legs of |weight(D,X)| * norm of the strand operator; loops d*d^(-pairs/2), paths d^(-pairs/2)*(sqrt d if both ends are used in the same layer)
import itertools,math
F=lambda x,y:[(0,x,y),(1,x,y),(0,x+1,y),(1,x+1,y-1),(0,x+1,y-1),(1,x,y-1)]
nb=lambda v:[(1,v[1],v[2]),(1,v[1]-1,v[2]),(1,v[1],v[2]-1)] if v[0]==0 else [(0,v[1],v[2]),(0,v[1]+1,v[2]),(0,v[1],v[2]+1)]
def data(P):
    V=sorted({k for f in P for k in F(*f)}); E=[];ix={}
    for v in V:
        for u in nb(v):
            k=frozenset((v,u))
            if k not in ix: ix[k]=len(E); E.append((v,u))
    inc={v:[ix[frozenset((v,u))] for u in nb(v)] for v in V}; legs=[i for i,(a,b) in enumerate(E) if b not in inc]
    return V,E,inc,legs
def even_sets(V,E,inc,parity=0):   # edge sets with even degree at every vertex, as bit masks (linear algebra over F2)
    rows=[sum(1<<e for e in inc[v]) for v in V]; piv={}
    for r in rows:
        for p,q in piv.items():
            if r>>p&1: r^=q
        if r:
            p=r.bit_length()-1
            for k in piv:
                if piv[k]>>p&1: piv[k]^=r
            piv[p]=r
    free=[e for e in range(len(E)) if e not in piv]; basis=[]
    for e in free:
        b=1<<e
        for p,q in piv.items():
            if q>>e&1: b|=1<<p
        basis.append(b)
    out=[0]
    for b in basis: out+=[x^b for x in out]
    return out
def table(P,w,n):
    V,E,inc,legs=data(P); X=even_sets(V,E,inc)
    # arrow configurations: bit e = 1 arrow to E[e][0]. in-degree even at every vertex: affine space; reference by brute solution
    into=lambda D,v,e:(D>>e&1)==(E[e][0]==v)
    D0=None
    par=[sum(1 for e in inc[v] if E[e][0]!=v)&1 for v in V]   # in-degree parity for D=0 (arrow to the second end)
    # solve A D = par
    rows=[(sum(1<<e for e in inc[v]),par[i]) for i,v in enumerate(V)]; piv={}
    for r,b in rows:
        for p,(q,c) in piv.items():
            if r>>p&1: r^=q;b^=c
        p=r.bit_length()-1
        for k in list(piv):
            if piv[k][0]>>p&1: piv[k]=(piv[k][0]^r,piv[k][1]^b)
        piv[p]=(r,b)
    D0=sum(1<<p for p,(q,b) in piv.items() if b); Ds=[D0^x for x in X]; assert all(sum(into(D0,v,e) for e in inc[v])%2==0 for v in V)
    lm=sum(1<<e for e in legs); groups={}
    for D in Ds: groups.setdefault(D&lm,[]).append(D)
    res={}
    for x in X:
        if x==0: continue
        vs=[v for v in V if any(x>>e&1 for e in inc[v])]; comp=[];seen=set()
        for v in vs:
            if v in seen: continue
            st=[v];c=[];seen.add(v)
            while st:
                a=st.pop();c.append(a)
                for e in inc[a]:
                    if x>>e&1:
                        u=E[e][1] if E[e][0]==a else E[e][0]
                        if u in inc and u not in seen: seen.add(u);st.append(u)
            ends=[(e,a) for a in c for e in inc[a] if x>>e&1 and e in legs]; comp.append((c,ends))
        best={}
        for a,G in groups.items():
            s={}
            for D in G:
                pw=0
                for c,ends in comp:
                    pairs=sum(1+(1 if any(not x>>e&1 and into(D,v,e) for e in inc[v]) else 0) for v in c)
                    pw-=pairs
                    if not ends: pw+=2
                    elif into(D,ends[0][1],ends[0][0])==into(D,ends[1][1],ends[1][0]): pw+=1
                s[pw]=s.get(pw,0)+1/len(G)
            best[tuple(sorted(s.items()))]=1
        res[x]=(list(best),any(w==v for v in vs),any(n==v for v in vs))
    return res
def eps(res,d,first=False):
    A=B=0
    for pats,hw,hn in res.values():
        if hn and not first: continue
        t=max(sum(c*d**(p/2) for p,c in q) for q in pats)
        if hw: A+=t
        else: B+=t
    return A,B
if __name__=="__main__":
    R=table([(0,0),(1,0),(0,1)],(0,1,0),(1,0,0))
    for d in list(range(6,41))+[50,60,80,100]:
        A,B=eps(R,d); e=A/(1-B) if B<1 else float("inf"); print(d,"strands through w %.5f others %.4f f <= %.5f  31 f = %.3f"%(A,B,2*e/(1+e),62*e/(1+e)))

# geometry_one.py : the detour around a lost patch: disc Delta_u, boundary path K_u, largest distance, largest number N of new vertices.
# Representation: faces of the honeycomb = points of Z^2 (triangular lattice), vertices = triples of mutually adjacent faces, discs = sets of faces.
import sys
D6=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def vat(f): # the six vertices (triples) of a face
    return [frozenset((f,(f[0]+D6[i][0],f[1]+D6[i][1]),(f[0]+D6[(i+1)%6][0],f[1]+D6[(i+1)%6][1]))) for i in range(6)]
def nb(v): # three neighbours: share two faces
    v=list(v); out=[]
    for i in range(3):
        a,b=[v[j] for j in range(3) if j!=i]
        c=[g for g in ((a[0]+d[0],a[1]+d[1]) for d in D6) if (g[0]-b[0],g[1]-b[1]) in D6 and g!=v[i]]; assert len(c)==1
        out.append(frozenset((a,b,c[0])))
    return out
def ball(u,r):
    d={u:0}; q=[u]
    for v in q:
        if d[v]<r:
            for w in nb(v):
                if w not in d: d[w]=d[v]+1; q.append(w)
    return d
def patch(u): return {v for f in u for v in vat(f)}
def touch(P,Q): return bool(P&Q) or any(w in Q for v in P for w in nb(v))
def simply(F): # face set connected and its complement (in a box) connected
    F=set(F)
    def comp(S):
        s=next(iter(S)); seen={s}; st=[s]
        while st:
            f=st.pop()
            for d in D6:
                g=(f[0]+d[0],f[1]+d[1])
                if g in S and g not in seen: seen.add(g); st.append(g)
        return seen==S
    box={(x,y) for x in range(-14,15) for y in range(-14,15)}
    return comp(F) and comp(box-F)
def disc(u):
    dist=ball(u,14); Q=patch(u); assert len(Q)==13
    R={x for x in dist if dist[x]<=12 and touch(patch(x),Q)}
    F={f for x in R for f in x}                # smallest union of faces with R in its interior
    clo={v for f in F for v in vat(f)}; inn={v for v in clo if v<=F}; ring=clo-inn
    assert R<=inn and simply(F) and all(sum(1 for w in nb(v) if w in ring and len(v&w&F)==1)==2 for v in ring)
    return R,F,clo,inn,ring,dist
U=[frozenset(((0,0),(1,0),(0,1))),frozenset(((0,0),(1,0),(1,-1)))]   # one vertex of each kind
sh=lambda v,a,b:frozenset((x+a,y+b) for x,y in v)
def kind(v): # (kind, translation)
    for k,u in enumerate(U):
        a,b=min(v),min(u)
        if sh(u,a[0]-b[0],a[1]-b[1])==v: return k,a[0]-b[0],a[1]-b[1]
data=[disc(u) for u in U]; N=0; hist={}
for k,u in enumerate(U):
    R,F,clo,inn,ring,dist=data[k]
    print("kind",k,"blocked",len(R),"faces",len(F),"ring",len(ring),"interior",len(inn),"rho(ring)",max(dist[v] for v in ring),"max distance in the closed disc",max(dist[v] for v in clo),"min distance of the ring",min(dist[v] for v in ring))
    for w in ring:
        kk,a,b=kind(w); new=sum(1 for z in data[kk][4] if sh(z,a,b) not in clo); hist[new]=hist.get(new,0)+1; N=max(N,new)
        old=sum(1 for z in ring if z in {sh(q,a,b) for q in data[kk][3]}); hist[("swallowed",old)]=hist.get(("swallowed",old),0)+1
print("new vertices, histogram",{k:v for k,v in sorted((k,v) for k,v in hist.items() if isinstance(k,int))}); print("old ring vertices swallowed by the interior of the new disc",{k[1]:v for k,v in sorted(((k,v) for k,v in hist.items() if not isinstance(k,int)))})
print("RESULT N =",N,"OK" if N<=31 else "DIFFERENT")

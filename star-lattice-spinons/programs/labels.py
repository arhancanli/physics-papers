# Which sets of legs occur for a patch with one or two odd vertices (exactly one edge of D there)? One hexagon against the union of all faces at both.
import itertools
def nb(v):
    t,x,y=v; return [(1-t,x,y),(1-t,x-1,y),(1-t,x,y-1)] if t==0 else [(0,x,y),(0,x+1,y),(0,x,y+1)]
def face(x,y): return [(0,x,y),(1,x,y),(0,x+1,y),(1,x+1,y-1),(0,x+1,y-1),(1,x,y-1)]
def occ(R,odd):
    R=sorted(set(R)); E=sorted({frozenset((v,w)) for v in R for w in nb(v)},key=lambda e:sorted(e)); legs=[e for e in E if len([v for v in e if v in R])==1]; inn=[e for e in E if e not in legs]
    lab=set(); 
    idx={e:i for i,e in enumerate(inn+legs)}; inc={v:[idx[frozenset((v,w))] for w in nb(v)] for v in R}; st=[()]
    order=inn+legs
    def rec(k,D):
        if k==len(order): lab.add(tuple(D[len(inn):])); return
        for s in (0,1):
            D.append(s); ok=True
            for v in order[k]:
                if v in inc:
                    d=[D[i] if i<len(D) else None for i in inc[v]]
                    if None not in d:
                        t=sum(d); ok&=(t==1) if v in odd else t in (0,2)
            if ok: rec(k+1,D)
            D.pop()
    rec(0,[]); return len(lab),2**(len(legs)-1)
F=face(0,0)
for i in range(1,6): print("hexagon, odd vertices 0 and",i,"labels (sets of legs) that occur, of all of the right parity:",occ(F,{F[0],F[i]}))
print("hexagon, one odd vertex:",occ(F,{F[0]}))
def faces_at(v):
    return [f for x in range(-3,4) for y in range(-3,4) for f in [face(x+v[1],y+v[2])] if v in f]
for i in range(1,6):
    R=[w for v in (F[0],F[i]) for f in faces_at(v) for w in f]; print("all faces at both, odd 0 and",i,occ(R,{F[0],F[i]}))

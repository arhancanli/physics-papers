# geometry_two.py : the detour, written separately from geometry_one.py. Vertices of the honeycomb lattice as (type, x, y); the disc is found by a flood fill from outside.
# Checks: the disc Delta_u = all faces that have a vertex in R_u; R_u lies in its interior; its boundary is one simple closed path K_u of 48 vertices; every vertex of the disc is at most 9 steps from u;
# for w on K_u at most N = 31 vertices of K_w lie outside Delta_u. Also a control: with a larger disc the numbers must change.
import sys
def around(v): t,x,y=v; return [(1,x,y),(1,x-1,y),(1,x,y-1)] if t==0 else [(0,x,y),(0,x+1,y),(0,x,y+1)]
def corners(f): x,y=f; return [(0,x,y),(1,x,y),(0,x+1,y),(1,x+1,y-1),(0,x+1,y-1),(1,x,y-1)]
def faces(v): t,x,y=v; return [(x,y),(x-1,y),(x-1,y+1)] if t==0 else [(x,y),(x-1,y+1),(x,y+1)]
assert all(v in corners(f) for v in ((0,0,0),(1,0,0)) for f in faces(v)) and all(len(set(corners(f)))==6 for f in ((0,0),(3,-2)))
def patch(u): return {z for f in faces(u) for z in corners(f)}
def sites(S): return {frozenset((v,u)) for v in S for u in around(v)}
def build(u,extra=0):
    dist={u:0}; q=[u]
    for v in q:
        if dist[v]<16:
            for z in around(v):
                if z not in dist: dist[z]=dist[v]+1; q.append(z)
    P=sites(patch(u)); R={v for v in dist if dist[v]<=13 and sites(patch(v))&P}; assert max(dist[v] for v in R)<=8
    for _ in range(extra): R|={z for v in R for z in around(v)}
    F={f for v in R for f in faces(v)}; far=(u[1]+40,u[2]); out={far}; st=[far]             # flood fill of the faces outside, over common edges
    while st:
        x,y=st.pop()
        for g in ((x+1,y),(x-1,y),(x,y+1),(x,y-1),(x+1,y-1),(x-1,y+1)):
            if g not in F and g not in out and abs(g[0]-u[1])<=40 and abs(g[1]-u[2])<=40: out.add(g); st.append(g)
    assert len(out)+len(F)==81*81                                                            # complement connected
    st=[next(iter(F))]; seen=set(st)
    while st:
        x,y=st.pop()
        for g in ((x+1,y),(x-1,y),(x,y+1),(x,y-1),(x+1,y-1),(x-1,y+1)):
            if g in F and g not in seen: seen.add(g); st.append(g)
    assert seen==F
    disc={z for f in F for z in corners(f)}; inner={z for z in disc if all(f in F for f in faces(z))}; edge=disc-inner
    step={z:[t for t in around(z) if sum(1 for f in faces(z) if f in F and f in faces(t))==1] for z in edge}; assert all(len(t)==2 and set(t)<=edge for t in step.values())
    path=[min(edge)]; path.append(step[path[0]][0])
    while path[-1]!=path[0]: path.append(next(t for t in step[path[-1]] if t!=path[-2]))
    path.pop(); assert len(path)==len(edge)==len(set(path)) and R<=inner and u in inner
    return R,F,disc,path,max(dist[z] for z in disc),min(dist[z] for z in path)
def run(extra=0):
    D={t:build((t,0,0),extra) for t in (0,1)}; new={}
    for t in (0,1):
        for w in D[t][3]:
            k=sum(1 for s,x,y in D[w[0]][3] if (s,x+w[1],y+w[2]) not in D[t][2]); new[k]=new.get(k,0)+1
    return D,new
if __name__=="__main__":
    D,new=run(); ok=max(new)==31
    for t in (0,1): R,F,disc,path,rho,r=D[t]; ok&=(len(R),len(F),len(path),rho)==(61,42,48,9); print("type",t,": blocked",len(R),"faces",len(F),"boundary path",len(path),"largest distance in the disc",rho,"distance of the path",r)
    print("new vertices after one failure:",dict(sorted(new.items()))); _,c=run(1); ok&=max(c)!=31; print("control, disc one layer larger: largest number",max(c))
    # the number of sites of a patch and of one term of the Hamiltonian
    tile=lambda m,n:[(0,0),(1,0),(0,1)] and corners((m*1+n*(-1),m*1+n*2)); T={v for m in (0,1) for n in (0,1) for v in tile(m,n)}
    print("patch:",len(patch((0,0,0))),"triangles,",len(sites(patch((0,0,0)))),"sites; term F:",len(T),"triangles,",len(sites(T)),"sites"); ok&=(len(T),len(sites(T)),len(sites(patch((0,0,0)))))==(24,43,24)
    print("RESULT geometry_two N =",max(new),"OK" if ok else "FAIL")

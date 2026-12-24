# (a) literal kagome lattice, one spin 1/2 per site, sqrt3 x sqrt3 bond pattern: all perfect matchings by backtracking, literal overlaps from transition graphs, rank, topological classes, strand rule
# (b) larger patterns on the same kagome lattice (cells of 7 x 7 and 13 x 13) whose chains have 9 and 17 sites, all other sites frozen into singlets
import numpy as np, itertools, collections, sys, resource
sys.setrecursionlimit(100000)
def matchings(adj,sites,cap=10**6):
    un=set(sites);out=[];cur=[]
    def rec():
        if not un: out.append(frozenset(cur)); return
        s=min(un,key=lambda q:sum(w in un for w in adj[q])); un.discard(s)
        for w in [w for w in adj[s] if w in un]: un.discard(w); cur.append(frozenset((s,w))); rec(); cur.pop(); un.add(w)
        un.add(s)
    rec(); return out
def pattern(M1,M2):
    col=lambda x,y:(x-y)%3; W=lambda x,y,k:(x%M1,y%M2,k); adj=collections.defaultdict(list); ori={}
    def bond(p,q): adj[p].append(q);adj[q].append(p);ori[frozenset((p,q))]=(p,q)
    nbk=collections.defaultdict(set); downs=[]
    for x in range(M1):
        for y in range(M2):
            t=[W(x,y,k) for k in range(3)]
            for i in range(3): nbk[t[i]]|=set(t)-{t[i]}
            if col(x,y)!=2:
                for i in range(3): bond(t[i],t[(i+1)%3])
            d=[W(x,y,1),W(x+1,y,0),W(x+1,y-1,2)]
            for i in range(3): nbk[d[i]]|=set(d)-{d[i]}
            z={col(q[0],q[1]):q for q in d}; assert len(z)==3; bond(z[0],z[2]); bond(z[2],z[1]); downs.append(z)
    assert all(len(v)==4 for v in nbk.values()) and all(set(tuple(b)[1:]) <= nbk[tuple(b)[0]] for b in ori)
    return adj,ori,downs
def overlap(D,E,ori):
    mD={};mE={}
    for b in D: p,q=tuple(b); mD[p]=q;mD[q]=p
    for b in E: p,q=tuple(b); mE[p]=q;mE[q]=p
    seen=set();v=1.0
    for s in mD:
        if s in seen: continue
        loop=[s];seen.add(s);u=s;tm=0
        while True:
            u=(mD if tm==0 else mE)[u]; tm^=1
            if u==s: break
            loop.append(u);seen.add(u)
        n=len(loop)//2; sg=1
        for i in range(0,2*n,2):
            p,q=loop[i],loop[i+1]; sg*=1 if ori[frozenset((p,q))]==(p,q) else -1       # D-dimer: from even to odd position
            r=loop[(i+2)%(2*n)]; sg*=1 if ori[frozenset((r,q))]==(r,q) else -1           # E-dimer: from even (r) to odd (q)
        v*=sg*2.0**(1-n)
    return v
for M1,M2 in ((3,3),(6,3),(6,6)):
    adj,ori,downs=pattern(M1,M2); m=matchings(adj,sorted(adj)); Nc=M1*M2//3
    print("kagome torus %dx%d: %d sites, %d cells of nine; coverings %d (expected %d)"%(M1,M2,len(adj),Nc,len(m),2**(Nc+1) if Nc%2==0 else 0)); assert len(m)==(2**(Nc+1) if Nc%2==0 else 0)
    if (M1,M2)!=(6,3): 
        if len(m): sixsix=(m,ori,downs)
        continue
    G=np.array([[overlap(a,b,ori) for b in m] for a in m]); ev=np.linalg.eigvalsh(G); print("  literal overlap matrix: smallest eigenvalue %.4g, rank %d of %d"%(ev[0],(ev>1e-9).sum(),len(m)))
    # arrows: in each down triangle the c-site is paired with a (arrow to b) or with b (arrow to a)
    arrow=lambda c:np.array([1 if frozenset((z[2],z[1])) in c else 0 for z in downs])     # 1: arrow to the a-triangle
    Ar=np.array([arrow(c) for c in m]); tri=lambda q:(q[0],q[1])
    ends=[(tri(z[0]),tri(z[1])) for z in downs]; worst=0
    for i in range(0,len(m),7):
        for j in range(len(m)):
            diff=[e for e in range(len(downs)) if Ar[i][e]!=Ar[j][e]]; g=collections.defaultdict(list)
            for e in diff: g[ends[e][0]].append(e); g[ends[e][1]].append(e)
            inc=collections.defaultdict(int)
            for e in range(len(downs)):
                if Ar[i][e]==Ar[j][e]: inc[ends[e][0] if Ar[i][e] else ends[e][1]]+=1
            assert all(len(v)==2 for v in g.values()); val=1.;todo=set(g)
            while todo:
                st=[todo.pop()];comp=[st[0]]
                while st:
                    u=st.pop()
                    for e in g[u]:
                        for w in ends[e]:
                            if w in todo: todo.discard(w);st.append(w);comp.append(w)
                L=len(comp);k=sum(inc[u] for u in comp); val*=2*.5**L*2**(-(L+k)/2)
            worst=max(worst,abs(val-abs(G[i,j])))
    print("  strand rule 2 tau^L 2^{-(L+k)/2} at tau=1/2 against literal overlaps: largest difference %.1e"%worst); assert worst<1e-12
    # classes modulo faces of the honeycomb superlattice = minimal 6-cycles through a c-triangle: found as 6-cycles of the graph 'ends'
    nb=collections.defaultdict(list)
    for e,(a,b) in enumerate(ends): nb[a].append((b,e)); nb[b].append((a,e))
# faces from the plane geometry: the six c-sites around one c-triangle (its three corners and the three c-sites of the b..a pairs that close the hexagon)
def faces(M1,M2,downs):
    # honeycomb superlattice in the plane: walk always turning left; use the coordinates of up triangles (centre) unwrapped
    P=lambda x,y:np.array([x+.5*y,y*3**.5/2]); ends=[]; dirs=collections.defaultdict(list)
    for e,z in enumerate(downs):
        a,b=z[0][:2],z[1][:2]; best=min((np.linalg.norm(P(b[0]-a[0]+i*M1,b[1]-a[1]+j*M2)),i,j) for i in(-1,0,1) for j in(-1,0,1)); v=P(b[0]-a[0]+best[1]*M1,b[1]-a[1]+best[2]*M2)
        dirs[a].append((np.arctan2(v[1],v[0]),b,e)); dirs[b].append((np.arctan2(-v[1],-v[0]),a,e))
    F=set()
    for a in dirs:
        for th,b,e in dirs[a]:
            cyc=[e];u,be=b,e
            while True:
                D=sorted(dirs[u]); i=[t[2] for t in D].index(be); t=D[(i+1)%3]
                if t[2]==e and u==a: break
                cyc.append(t[2]); u,be=t[1],t[2]
                if len(cyc)>50: break
            F.add(frozenset(cyc))
    return F
m,ori,downs=sixsix; F=faces(6,6,downs); print("faces of the superlattice on 6x6:",len(F),"lengths",sorted({len(f) for f in F}))
code=lambda v:int("".join(map(str,v)),2); ar=[[1 if frozenset((z[2],z[1])) in c else 0 for z in downs] for c in m]; idx={code(a):i for i,a in enumerate(ar)}; seen=[0]*len(m); sizes=[]
fm=[sum(1<<(len(downs)-1-e) for e in f) for f in F]; keys=list(idx)
for k0 in keys:
    if seen[idx[k0]]: continue
    st=[k0];seen[idx[k0]]=1;n=0
    while st:
        k=st.pop();n+=1
        for f in fm:
            w=k^f
            if not seen[idx[w]]: seen[idx[w]]=1;st.append(w)
    sizes.append(n)
print("classes modulo hexagon moves (6x6, 108 spins):",sizes); assert sizes==[2048]*4
# (b) pattern with chains of nine
def big(k,steps):
    base=[steps,[(d%3)+1 for d in steps],[((d+1)%3)+1 for d in steps]]; used=[];verts=collections.Counter(); T=2  # T x T cells to see the wrap
    n=k*T; edge=lambda x,y,d:(x%n,y%n,d)   # kagome site = edge of h0 at A(x,y) in direction d: to B(x,y),B(x-1,y),B(x,y-1)
    off={1:(0,0),2:(-1,0),3:(0,-1)}; chains=[]
    for X in range(T):
        for Y in range(T):
            for seq in base:
                x,y=k*X,k*Y; ch=[]; vs=[]
                for i,d in enumerate(seq):
                    if i%2==0: ch.append(edge(x,y,d)); x,y=x+off[d][0],y+off[d][1]; vs.append(('B',x%n,y%n))
                    else: x,y=x-off[d][0],y-off[d][1]; ch.append(edge(x,y,d)); vs.append(('A',x%n,y%n))
                chains.append((ch,('A',k*X%n,k*Y%n),vs))
    al=[s for c in chains for s in c[0]]; assert len(set(al))==len(al),"chains overlap"
    inner=[v for c in chains for v in c[2][:-1]]; assert len(set(inner))==len(inner)
    ends=collections.Counter(c[1] for c in chains)+collections.Counter(c[2][-1] for c in chains); assert set(ends.values())=={3} and len(ends)==2*T*T and not set(ends)&set(inner)
    H=collections.defaultdict(set)
    for c in chains: H[c[1]].add(c[2][-1]);H[c[2][-1]].add(c[1])
    allsites={(x,y,d) for x in range(n) for y in range(n) for d in (1,2,3)}; rest=allsites-set(al)
    vof=lambda s:(('A',s[0],s[1]),('B',(s[0]+off[s[2]][0])%n,(s[1]+off[s[2]][1])%n)); at=collections.defaultdict(list)
    for s in rest:
        for v in vof(s): at[v].append(s)
    adj={s:[w for v in vof(s) for w in at[v] if w!=s] for s in rest}; comp=[];todo=set(rest)
    while todo:
        st=[todo.pop()];c=1
        while st:
            for w in adj[st.pop()]:
                if w in todo: todo.discard(w);st.append(w);c+=1
        comp.append(c)
    # rest = edges of a graph on the vertices of h0: cut every component into paths of two edges (depth-first search, postorder); possible iff the number of edges is even
    pairs=[];state={};par={}
    pend=collections.defaultdict(list); usedE=set()
    for r in list(at):
        if r in state: continue
        order=[];st=[(r,None)]; state[r]=0; stack=[(r,iter(at[r]))]; par[r]=None
        while stack:
            v,it=stack[-1]; nxt=None
            for s in it:
                if s in usedE: continue
                usedE.add(s); w=[u for u in vof(s) if u!=v][0]
                if w in state: pend[v].append(s)          # back edge: given to v
                else: nxt=(w,s); break
            if nxt: state[nxt[0]]=0; par[nxt[0]]=(v,nxt[1]); stack.append((nxt[0],iter(at[nxt[0]])))
            else:
                stack.pop(); L=pend[v]
                while len(L)>=2: pairs.append((L.pop(),L.pop()))
                if par[v]:
                    if L: pairs.append((L.pop(),par[v][1]))
                    else: pend[par[v][0]].append(par[v][1])
    M=pairs; assert all(set(vof(a))&set(vof(b)) for a,b in M) and len({s for q in M for s in q})==2*len(M)
    print("pattern %dx%d cell: %d sites per cell, chains of %d, frozen pairs per cell %.1f, components of the rest %s, rest perfectly matched: %s"%(k,k,3*k*k,len(steps),len(M)/T**2,sorted(set(comp)),2*len(M)==len(rest))); return 2*len(M)==len(rest)
for k in (7,13):     # k even leaves an odd number of sites per cell: impossible
    j=(k-1)//3; seq=[1]+[-2,1,-3,1]*j; assert big(k,[abs(d) for d in seq])
print("RESULT kagome_pattern OK maxrss %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

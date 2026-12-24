# Tests of the lemmas on angles, closing ratios, strand sums and finished clusters, with literal spin vectors on one and two hexagons. Floating point.
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from regions import *
for fs,secs in (([(0,0)],(0,2,4)),([(0,0),(1,0)],(5,3))):      # 2Sz has the parity of the number of legs pointing out: even for one face (6 legs, 12 edges), odd for two (8 legs, 19 edges)
    for m in secs:
        for tau in (.5,.9):
            G=Gram(fs,m,False); Z0=G.Z(tau,None); lo_=9;hi_=0
            for v in G.R:
                for S0 in ([],[w for w in nb(v) if w in G.R][:1],random.sample([w for w in G.R if w!=v],3)):
                    a,b=ext(G.Z(tau,None,G.mask(set(S0)|{v})),G.Z(tau,None,G.mask(set(S0))) if S0 else Z0); lo_=min(lo_,a);hi_=max(hi_,b)
            assert lo_>=.25-1e-9 and hi_<=1/(1-tau**2)+1e-6
            loops,paths=strands(set(G.R),G.E,G.L); w1=w2=0; P=sorted(paths,key=lambda t:sorted(t[0])); random.shuffle(P)
            for (ed,vs),kind in [(l,0) for l in loops]+[(p,1) for p in P[:25]]:
                M=G.mask(vs); fl=sum(1<<i for i in ed); T=G.Z(tau,None,0,fl,M); T=(T+T.T)/2; q=max(abs(np.array(ext(T,G.Z(tau,None,M))))); L=len(vs)
                r=q/(2*(tau/2**.5)**L if kind==0 else 2**.5*tau*(tau/2**.5)**L); w1,w2=(max(w1,r),w2) if kind==0 else (w1,max(w2,r))
            assert max(w1,w2)<=1+1e-5
            print("faces %d, Sz %d, tau %.1f, labels %d: closing ratios in [%.4f, %.4f] (allowed [0.25, %.4f]); strand sums, value/bound: loops %.3f, paths %.3f"%(len(fs),m,tau,G.n,lo_,hi_,1/(1-tau**2),w1,w2))
# sign of the chain: with overlap -tau the sum with factor (-1)^{arrows to B-type ends} has the same Gram matrix up to signs of the labels
G=Gram([(0,0)],0,True); H=Gram([(0,0)],0,False); X=G.col[:,None]^G.col[None,:]; ham=np.vectorize(lambda t:bin(int(t)).count("1"))(X)
a=G.red(G.K*(-.5)**ham); b=H.red(H.K*.5**ham); print("sign of the chain overlap absorbed: | |a|-|b| | = %.1e, same spectrum %.1e"%(abs(abs(a)-abs(b)).max(),abs(np.linalg.eigvalsh(a)-np.linalg.eigvalsh(b)).max()))
# the lemma on finished clusters as a rank statement, clusters with loops inside loops included
faces_at=lambda v:[(v[0]+a,v[1]+b) for a in(-2,-1,0,1) for b in(-2,-1,0,1,2) if v in face(v[0]+a,v[1]+b)]
def nst(U): return {u for v in U for f in faces_at(v) for u in face(*f)}
def rank(vs):
    B={}
    for v in vs:
        while v:
            p=v.bit_length()-1
            if p in B: v^=B[p]
            else: B[p]=v;break
    return len(B)
def cycles(V,extra,eid):     # fundamental cycles of the graph on V (plus one outer vertex joined to all legs if extra)
    adj=collections.defaultdict(set)
    for v in V:
        for w in nb(v):
            if w in V: adj[v].add((w,tuple(sorted((v,w)))))
            elif extra: adj[v].add(("o",tuple(sorted((v,w))))); adj["o"].add((v,tuple(sorted((v,w)))))
    par={};out=[]
    for r in sorted(V):
        if r in par: continue
        par[r]=0; st=[r]; tree=set()
        while st:
            u=st.pop()
            for w,e in adj[u]:
                if w not in par: par[w]=par[u]^(1<<eid[e]) if e in eid else par[u]; tree.add(e); st.append(w)
        for u in list(adj):
            if u in par:
                for w,e in adj[u]:
                    if e not in tree and w in par: out.append(par[u]^par[w]^((1<<eid[e]) if e in eid else 0))
    return out
def rloop(v0,Lmax):
    while True:
        p=[v0];on={v0}
        while True:
            W=[w for w in nb(p[-1]) if w not in on or (w==v0 and len(p)>=6)]
            if not W or len(p)>Lmax: break
            w=random.choice(W)
            if w==v0: return p
            p.append(w);on.add(w)
def outer(fs):   # boundary loop of a set of faces (simply connected): vertices of edges met once
    c=collections.Counter(tuple(sorted((f[i],f[(i+1)%6]))) for f in map(lambda t:face(*t),fs) for i in range(6)); ed=[e for e in c if c[e]==1]; return {v for e in ed for v in e},len(ed)
bad=0;done=0;nested=0
def test(loops):
    U=set().union(*loops); N=nst(U); B=nst(nst(N)); E={tuple(sorted((v,w))) for v in U for w in nb(v)}; eid={e:i for i,e in enumerate(sorted(E))}
    xs={v[0] for v in B};ys={v[1] for v in B}; Bf={v for x in range(min(xs)-1,max(xs)+2) for y in range(min(ys)-1,max(ys)+2) for v in face(x,y)}      # a parallelogram around it
    return rank(cycles(N,False,eid)),rank(cycles(Bf,True,eid))
for t in range(60):
    l=[set(rloop((0,0,0),24))]
    if t%2:      # add a second loop in linked position
        for _ in range(200):
            v=random.choice(sorted(nst(l[0])-l[0])); q=set(rloop(v,14))
            if not q&l[0]: l.append(q);break
    a,b=test(l); done+=1; bad+=a!=b
for rad in (2,3):    # nested: big ring around (0,0) with a hexagon inside, linked or not to it
    fs=[(x,y) for x in range(-rad,rad+1) for y in range(-rad,rad+1) if abs(x+y)<=rad]; ring,L=outer(fs); a,b=test([ring,set(face(0,0))]); nested+=1; print("nested loops: ring of length %d around a hexagon, ranks %d %d%s"%(L,a,b,"" if rad==2 else " (not linked: N* has two parts, equality not required)")); bad+=(a!=b and rad==2)
a,b=test([set(face(0,0))]); print("single hexagon ranks",a,b); U=set(face(0,0)); eid={e:i for i,e in enumerate(sorted({tuple(sorted((v,w))) for v in U for w in nb(v)}))}; print("control: cycles on the hexagon and its neighbours only: rank",rank(cycles(U|{w for v in U for w in nb(v)},False,eid)),"against",b)
print("cluster rank tests:",done+nested,"failures",bad); assert bad==0
# the lemma "angles multiply" on an independent frustration-free system (AKLT chain, 7 sites) : c(X,Y) <= c(X1,Y) c(X,Y2)
Sz=np.diag([1.,0,-1]);Sp=np.sqrt(2)*np.diag([1.,1],1);h=np.kron(Sz,Sz)+.5*(np.kron(Sp,Sp.T)+np.kron(Sp.T,Sp)); P2=h/2+h@h/6+np.eye(9)/3; w,U_=np.linalg.eigh(P2)
def gs(l,n=7):  # orthonormal kernel of the chain with l sites
    H=sum(np.kron(np.kron(np.eye(3**i),P2),np.eye(3**(l-2-i))) for i in range(l-1)); w,v=np.linalg.eigh(H); return v[:,w<1e-9]
g={l:gs(l) for l in (3,4,5,6)}; H7=None
def app(v,a,l): t=v.reshape(3**a,3**l,-1); return np.einsum('ij,ajb->aib',g[l],np.einsum('ji,ajb->aib',g[l],t)).reshape(-1)
def cc(l1,l2):    # X = first l1, Y = last l2 of 7 sites
    A=[lambda v:app(v,0,l1),lambda v:app(v,7-l2,l2)]; V=np.linalg.qr(rng.normal(size=(2187,12)))[0]
    f=lambda v:A[0](A[1](A[0](v)))
    for _ in range(60): V=np.linalg.qr(np.stack([f(V[:,i]) for i in range(12)],1))[0]
    M=V.T@np.stack([f(V[:,i]) for i in range(12)],1); w=np.sort(np.linalg.eigvalsh((M+M.T)/2))[::-1]; return np.sqrt(max(w[4],0)),w[:4]
cXY,one=cc(5,6); c1,_=cc(3,6); c2,_=cc(5,4); print("angles multiply, AKLT chain: c(X,Y) = %.5f <= c(X1,Y) c(X,Y2) = %.5f x %.5f = %.5f"%(cXY,c1,c2,c1*c2)); assert cXY<=c1*c2+1e-9 and min(one)>1-1e-9
print("RESULT lemma_tests OK maxrss %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

# Regions of the honeycomb lattice, all coverings of a region, literal spin vectors and the matrices Z(S). No strand rule is used. Imported by lemma_tests.py and column_test.py.
import numpy as np, itertools, collections, resource, random
import scipy.sparse as sp, scipy.linalg as sl
rng=np.random.default_rng(1); random.seed(1)
def nb(v):
    x,y,s=v; return [(x,y,1),(x-1,y,1),(x,y-1,1)] if s==0 else [(x,y,0),(x+1,y,0),(x,y+1,0)]       # anticlockwise at both kinds of vertex
def face(x,y): return [(x,y,0),(x,y,1),(x+1,y,0),(x+1,y-1,1),(x+1,y-1,0),(x,y-1,1)]
def region(fs):
    R=sorted({v for f in fs for v in face(*f)}); E=sorted({tuple(sorted((v,w))) for v in R for w in nb(v)}); return R,E,[e for e in E if (e[0] in R)!=(e[1] in R)]
def coverings(R,E):
    # arrow = end index 0/1 of the edge; even number of arrows in at every vertex of R
    n=len(E); eq=[sum(1<<i for i,e in enumerate(E) if v in e) for v in R]; rhs=[sum(e[0]==v for e in E)%2 for v in R]      # bit=1: arrow to e[1]
    rows=[];piv=[]
    for a,b in zip(eq,rhs):
        for r,(ra,rb) in zip(piv,rows):
            if a>>r&1: a^=ra;b^=rb
        if a==0: assert b==0; continue
        p=a.bit_length()-1
        rows=[(ra^a,rb^b) if ra>>p&1 else (ra,rb) for ra,rb in rows]; rows.append((a,b)); piv.append(p)
    free=[i for i in range(n) if i not in piv]; out=[]
    for bits in itertools.product((0,1),repeat=len(free)):
        x=sum(1<<i for i,b in zip(free,bits) if b)
        for (ra,rb),p in zip(rows,piv):
            if (bin(x&ra&~(1<<p)).count("1")+rb)&1: x|=1<<p
        out.append(x)
    return out
class Gram:
    """columns: (covering D, spins of the legs with arrow out); entries on the 2^E spin configurations; sector: total Sz of the free leg spins = m"""
    def __init__(s,fs,m,sgn,dtype=np.float32):
        s.R,s.E,s.L=region(fs); s.C=coverings(s.R,s.E); E=s.E; pos={e:i for i,e in enumerate(E)}; Rs=set(s.R); leg=[pos[e] for e in s.L]; s.leg=leg
        ci=[];ri=[];va=[];s.col=[];s.lab=[]; k=0
        for D in s.C:
            tgt=[e[D>>i&1] for i,e in enumerate(E)]; out=[i for i in leg if tgt[i] not in Rs]; pairs=[]; sg0=1
            for v in s.R:
                inn=[j for j,w in enumerate(nb(v)) if tgt[pos[tuple(sorted((v,w)))]]==v]; assert len(inn) in (0,2)
                if inn: 
                    a,b=(inn if (inn[1]-inn[0])%3==1 else inn[::-1]); I=[pos[tuple(sorted((v,nb(v)[t])))] for t in (a,b)]; pairs.append(I)
            if sgn: sg0=(-1)**sum(t[2] for t in tgt)      # overlap -tau: literal chain sign; absorbed or not
            for sp_ in itertools.product((0,1),repeat=len(out)):
                if len(out)-2*sum(sp_)!=m: continue
                base=sum(1<<i for i,b in zip(out,sp_) if b)
                for ch in itertools.product((0,1),repeat=len(pairs)):
                    x=base;c=sg0*2.**(-len(pairs)/2)
                    for (i,j),t in zip(pairs,ch): x|=(1<<j) if t==0 else (1<<i); c*=1 if t==0 else -1
                    ri.append(x);ci.append(k);va.append(c)
                s.col.append(D); s.lab.append((tuple((i,D>>i&1) for i in leg),tuple(zip(out,sp_)))); k+=1
        ls=sorted(set(s.lab)); ix={l:i for i,l in enumerate(ls)}; s.g=np.array([ix[l] for l in s.lab]); s.n=len(ls)
        u,ri=np.unique(ri,return_inverse=True); W=sp.csr_matrix((np.array(va,dtype),(ri,ci)),shape=(len(u),k)); s.K=(W.T@W).toarray(); s.col=np.array(s.col,np.int64); s.k=k
    def mask(s,verts): return sum(1<<i for i,e in enumerate(s.E) if e[0] in verts or e[1] in verts)
    def red(s,M):   # sum over coverings with the same label
        T=np.zeros((s.n,s.k),np.float64); np.add.at(T,s.g,M); Z=np.zeros((s.n,s.n)); np.add.at(Z.T,s.g,T.T); return Z
    def Z(s,tau,sel,eqmask=0,flip=0,fmask=0):
        X=s.col[:,None]^s.col[None,:]; ham=np.array([bin(i).count("1") for i in range(1<<10)]); h=sum(ham[(X>>(10*j))&1023] for j in range(3))
        ok=((X&eqmask)==0)&((X&fmask)==flip); return s.red(np.where(ok,s.K*tau**h,0))
def ext(A,B): w=sl.eigh(A,B,eigvals_only=True); return w[0],w[-1]
def strands(R,E,L):
    adj=collections.defaultdict(list)
    for i,e in enumerate(E):
        for v in e:
            if v in R: adj[v].append((i,e))
    loops=set();paths=set()
    def go(v,used,vis,start):
        for i,e in adj[v]:
            if i in used: continue
            w=e[0] if e[1]==v else e[1]
            if w not in R: paths.add((frozenset(used|{i}),frozenset(vis)))
            elif w not in vis: go(w,used|{i},vis|{w},start)
    for i,e in enumerate(E):
        if (e[0] in R)!=(e[1] in R): v=e[0] if e[0] in R else e[1]; go(v,{i},{v},i)
    def lo(v,used,vis,s0):
        for i,e in adj[v]:
            if i in used: continue
            w=e[0] if e[1]==v else e[1]
            if w==s0 and len(vis)>2: loops.add((frozenset(used|{i}),frozenset(vis)))
            elif w in R and w not in vis and w>s0: lo(w,used|{i},vis|{w},s0)
    for v in R: lo(v,set(),{v},v)
    return loops,paths

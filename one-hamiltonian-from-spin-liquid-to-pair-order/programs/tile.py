# Lemma 5 (own program, exact modulo a prime), null vector of the tile with a vison, Lemma 7 on random graphs, true H at N=2 (144 sites, 43-site blocks)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *; import itertools,random
from fractions import Fraction
p=2147483629
def rank(M):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]
        if k!=r: M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        rows=np.nonzero(M[:,c])[0]; rows=rows[rows!=r]
        M[rows]=(M[rows]-M[rows,c][:,None]*M[r][None,:])%p; r+=1
        if r==M.shape[0]: break
    return r
# tile: triangle i has spokes i,i+1 and leg 6+i, anticlockwise spoke i -> leg -> spoke i+1 (i->leg, leg->i+1, i+1->i)
def coverings(S,E,zero):
    # zero: legs used inside. returns list of pairings (x->y)
    out=[]
    for dirs in itertools.product((0,1),repeat=6-len(S)):
        sp=[i for i in range(6) if i not in S]; use=dict(zip(sp,dirs)); ok=True; D=[]
        for i in range(6):
            a=i in use and use[i]==1        # spoke i used in triangle i
            b=(i+1)%6 in use and use[(i+1)%6]==0
            l=i in zero
            k=a+b+l
            if k%2: ok=False;break
            if k==2: D.append((i,6+i) if (a and l) else ((6+i,(i+1)%6) if (b and l) else ((i+1)%6,i)))
        if ok: out.append(D)
    return out
def vec(sites,D,lab,sg=1):
    pos={x:i for i,x in enumerate(sites)}; v={0:sg}
    for l,s in lab.items():
        if s==2: v={c|1<<pos[l]:w for c,w in v.items()}
    for x,y in D:
        v={**{c|1<<pos[y]:w for c,w in v.items()},**{c|1<<pos[x]:-w for c,w in v.items()}}
    return v
def case(S,E,mode='sum'):
    sites=[x for x in range(6) if x not in S]+[6+i for i in range(6) if i not in E]; cols=[]
    for l in itertools.product((0,1,2),repeat=6-len(E)):
        legs=[i for i in range(6) if i not in E]; zero={i for i,t in zip(legs,l) if t==0}; lab={6+i:t for i,t in zip(legs,l) if t}
        cv=coverings(S,E,zero)
        if not cv: continue
        vs=[vec(sites,D,lab) for D in cv]
        if mode=='sum' : vs=[vs]
        elif mode=='diff': vs=[[vs[0],{c:-w for c,w in vs[1].items()}]]
        else: vs=[[v] for v in vs]
        for grp in vs:
            t={}
            for v in grp:
                for c,w in v.items(): t[c]=t.get(c,0)+w
            cols.append(t)
    M=np.zeros((1<<len(sites),len(cols)),np.int64)
    for j,t in enumerate(cols):
        for c,w in t.items(): M[c,j]=w
    M=M[np.any(M!=0,axis=1)]
    return len(cols),rank(M)
seen=set(); tot=bad=0; cols=0
for S in itertools.chain.from_iterable(itertools.combinations(range(6),k) for k in range(7)):
    key=min(tuple(sorted((x+r)%6 for x in S)) for r in range(6))
    if key in seen: continue
    seen.add(key)
    for k in range(7):
        for E in itertools.combinations(range(6),k):
            c,r=case(set(S),set(E)); tot+=1; cols+=c; bad+=(c!=r)
print('Lemma 5: cases',tot,'vectors',cols,'dependent cases',bad, flush=True)
print('tile, equal signs (labels,rank)',case(set(),set()),' control, opposite signs',case(set(),set(),'diff'),' all single coverings',case(set(),set(),'all'),flush=True)
# Lemma 7
random.seed(5); tested=comp=0; dis0=0
for trial in range(400):
    nv=random.randint(3,6); alle=list(itertools.combinations(range(nv),2)); tree=[(random.randrange(i),i) for i in range(1,nv)]
    ex=[e for e in alle if e not in tree]; random.shuffle(ex); ed=tree+ex[:random.randint(0,min(len(ex),8-len(tree)))]
    ch=[(i,j) for i,j in itertools.combinations(range(len(ed)),2) if set(ed[i])&set(ed[j])]; adj=set(ch)|{(j,i) for i,j in ch}
    for k in range(1,len(ed)//2+1):
        P=[frozenset(c) for c in itertools.combinations(ch,k) if len({x for q in c for x in q})==2*k]
        if not P: continue
        idx={q:i for i,q in enumerate(P)}; par=list(range(len(P)))
        def f(i):
            while par[i]!=i: par[i]=par[par[i]]; i=par[i]
            return i
        for q in P:
            used={x for c in q for x in c}
            for x in set(range(len(ed)))-used:
                for c in q:
                    for y,z in (c,c[::-1]):
                        if (x,y) in adj: par[f(idx[q])]=f(idx[(q-{c})|{(min(x,y),max(x,y))}])
        nc=len({f(i) for i in range(len(P))})
        if len(ed)>2*k: tested+=1; comp+=(nc!=1)
        else: dis0+=(nc!=1)
print('Lemma 7: random graphs with an empty edge',tested,'disconnected',comp,'; control without empty edge, disconnected',dis0,flush=True)
# true Hamiltonian, 4x4 tiles, N=1,2
L=tiles(4,4); n=L.n; g=L.flux(); can=L.c
def block(s0):
    c=[(0,0),(1,1),(-1,2),(0,3)]; T=[]
    for d in c: T+=L.star(L.pid[can((d[0]+s0[0],d[1]+s0[1]))])
    assert len(set(T))==24
    cnt={}
    for t in T:
        for x in L.tri[t]: cnt[x]=cnt.get(x,0)+1
    return T,cnt
for name,gg in (('flux pi',g),('uniform g',np.ones_like(g))):
    D=np.zeros((n,n),np.int64); B=[]
    for s0 in L.pts:
        T,cnt=block(s0); ins=np.zeros(n,bool); ins[list(cnt)]=True; leg=np.zeros(n,bool); leg[[x for x in cnt if cnt[x]==1]]=True
        one=ins[:,None]^ins[None,:]; inner=(ins&~leg)[:,None]|(ins&~leg)[None,:]
        D+=np.where(one,inner,(ins[:,None]&ins[None,:])&inner)
        b=np.zeros((n,n),np.int64)
        for t in T:
            for i in range(3):
                x,y=L.tri[t][i],L.tri[t][(i+1)%3]; b[x,y]=b[y,x]=gg[3*t+i]
        B.append(b)
    blk=(len(cnt),int(leg.sum())); off=~np.eye(n,dtype=bool); N=np.array([(b*b).sum() for b in B])
    M=np.array([[((B[i]*B[j])[off]/D[off]).sum()/np.sqrt(N[i]*N[j]) for j in range(len(B))] for i in range(len(B))])
    w=np.linalg.eigvalsh(M)
    print('true H, 144 sites,',name,'block (sites,legs)',blk,'smallest diagonal for 2 electrons',D[off].min(),'largest eigenvalues (1 = zero energy)',np.round(w[-4:],10))
    mi=min(sum(1 for s0 in L.pts for (T,c) in [block(s0)] if c.get(x,0)==2) for x in range(3)); print('  one electron: lowest energy',mi)
print('peak MB',peak())
ok=bad==0 and cols==13123 and tot==896 and comp==0 and case(set(),set(),'diff')==(365,364) and abs(w[-1]-1)<1e-9 and w[-2]<.5
print('tile.py','passed' if ok else 'FAILED'); sys.exit(0 if ok else 1)

# (1) fermion sign x pair function against the published state; (2) vison at each vacancy; (3) connectivity by elementary moves
from kag import *
import collections
def comps(items,moves):
    seen={};n=0
    for a in items:
        if a in seen: continue
        st=[a];seen[a]=n
        while st:
            u=st.pop()
            for v in moves(u):
                if v not in seen: seen[v]=n; st.append(v)
        n+=1
    return n,seen
def run(A,B):
    T=Torus(A,B);V=T.V;bt={frozenset(e):e for e in T.bonds}
    assert len(bt)==len(T.bonds)
    full=packings(V,T.bonds,V//2); side={D:tuple(sorted((z,T.bonds[e][0]) for e in D for z in e)) for D in full}
    inv={v:k for k,v in side.items()}
    def hexmove(D):
        s=dict(side[D])
        for h in T.hex:
            if len(set(h))<6: continue
            t=dict(s)
            for z in h:
                o=[i for i,tr in enumerate(T.tri) if z in tr]; t[z]=o[0] if s[z]==o[1] else o[1]
            k=tuple(sorted(t.items()))
            if k in inv: yield inv[k]
    n,cl=comps(full,hexmove)
    res={}
    for name,g in(("K",lambda e:T.bonds[e][1]),("uniform",lambda e:1)):
        S=collections.defaultdict(set)
        for D in full:
            p=psign(D)
            for e in D:p*=g(e)
            S[cl[D]].add(p)
        res[name]=[sorted(S[c]) for c in range(n)]
    print(f"{A}x{B} V={V} coverings {len(full)} hexagon classes {n}; signs per class K:{res['K']} uniform:{res['uniform']}",flush=True)
    nb=T.nb()
    for m in range(0,V-1,2):
        k=(V-m)//2
        if V>12 and not (m in(0,2) or k<=3): continue
        P=packings(V,T.bonds,k)
        if len(P)>250000: print("  m",m,"too many",len(P)); continue
        fs=[frozenset(frozenset(e) for e in D) for D in P]
        def mv(D):
            mate={}
            for e in D:
                a,b=tuple(e); mate[a]=b; mate[b]=a
            for x in range(V):
                if x in mate: continue
                for y in nb[x]:
                    if y in mate:
                        z=mate[y]; yield (D-{frozenset((y,z))})|{frozenset((x,y))}
        print(f"  m={m} packings {len(P)} components by elementary moves {comps(fs,mv)[0]}",flush=True); guard()
for s in((2,2),(2,3),(4,2)): run(*s)
# planar test of the vison at a vacancy: one hexagon tile with 12 sites + neighbours = open patch of a big torus
T=Torus(6,6)
def patch(hs):
    s=set()
    for h in hs:
        for i,t in enumerate(T.tri):
            if set(t)&set(T.hex[h]) and len(set(t)&set(T.hex[h]))==2: s.add(i)
    return s
def planar(hs,vac):
    ts=patch(hs); b=[e for e,v in T.bonds.items() if v[0] in ts]; sites=sorted({z for e in b for z in e})
    sites=[z for z in sites if z not in vac]; r={z:i for i,z in enumerate(sites)}
    bb={(r[p],r[q]):T.bonds[(p,q)] for p,q in b if p in r and q in r}
    out=collections.Counter()
    for D in packings(len(sites),bb,len(sites)//2):
        p=psign(D)
        for e in D:p*=bb[e][1]
        out[p]+=1
    return len(sites),dict(out)
h0=T.hex.index(next(h for h in T.hex if True)); i=2*6+2; nbh=[i,i+1,i+6]
c=set(T.hex[nbh[0]])&set(T.hex[nbh[1]])
print("planar, three hexagons, no vacancy / one boundary site taken off for parity:")
ts=patch(nbh); S=sorted({z for t in ts for z in T.tri[t]}); print(" sites",len(S))
inner=sorted(c); legs=[z for z in S if sum(z in T.tri[t] for t in ts)==1]
base=[] if len(S)%2==0 else [legs[0]]
print(" none",planar(nbh,base)); 
other=[legs[1]] if not base else []
print(" vacancy at an inner site",inner[0],planar(nbh,[inner[0]]+other))
print("peak MB",peak())

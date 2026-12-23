# Operator-level test of the slide (Lemmas 4.1, 4.2, 5.1), written separately: states are strings of creation operators, signs come from sorting,
# hopping has random phases, 1 to 3 spin states and (half of the runs) a uniform magnetic field.
# usage: slide_nn_2.py seed count [ok|wrongshift|fluxplain];  wrongshift: wrong lattice vector;  fluxplain: slide without the magnetic phase
import sys, random, cmath
from fractions import Fraction as Fr
seed=int(sys.argv[1]); COUNT=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'ok'
rng=random.Random(seed)
NN=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
col=lambda x:(x[0]+2*x[1])%3
add=lambda x,a:(x[0]+a[0],x[1]+a[1]); sub=lambda x,a:(x[0]-a[0],x[1]-a[1])
def tri_at(x):  # six triangles at x as (i,j,type)
    i,j=x; return [(i,j,0),(i-1,j,0),(i,j-1,0),(i,j-1,1),(i-1,j,1),(i-1,j-1,1)]
def verts(t):
    i,j,d=t; return ((i,j),(i+1,j),(i,j+1)) if d==0 else ((i+1,j),(i,j+1),(i+1,j+1))
def nbtri(t): # edge neighbours
    i,j,d=t; return [(i,j,1),(i-1,j,1),(i,j-1,1)] if d==0 else [(i,j,0),(i+1,j,0),(i,j+1,0)]
for t in ((2,3,0),(2,3,1)):
    for u in nbtri(t): assert len(set(verts(t))&set(verts(u)))==2
    for v in verts(t): assert t in tri_at(v)
def parity_sort(modes):
    m=list(modes); s=1
    for i in range(1,len(m)):
        k=i
        while k and m[k-1]>m[k]: m[k-1],m[k]=m[k],m[k-1]; s=-s; k-=1
        assert not(k and m[k-1]==m[k])
    return s,tuple(m)
def hop(state,x,y): # c*_x c_y on a sorted string {(site,spin)}, returns sign,state,spin or None
    m=list(state); k=[i for i,q in enumerate(m) if q[0]==y]
    if not k or any(q[0]==x for q in m): return None
    k=k[0]; s=(-1)**k; sp=m[k][1]; del m[k]; s2,m2=parity_sort([(x,sp)]+m); return s*s2,m2,sp
st=dict(cont=0,comp=0,shifted=0,images=0,hops=0,hopsShift=0,maxM=0.0,minF=99,minrow=99,maxarea=0.0,nested=0,bdry=0,fail=0)
def fail(msg):
    st['fail']+=1
    if st['fail']<=2: print('FAIL',msg)
def gd(a): x,y=a; z=-x-y; return max(abs(x),abs(y),abs(z))
def one():
    L=rng.choice([10,12,14]); m=4; g=rng.choice([1,2,2,3])
    Lam={(i,j) for i in range(L) for j in range(L)}
    box=[(i,j) for i in range(-m,L+m) for j in range(-m,L+m)]; big=set(box)
    ph={x:0 for x in box}
    for _ in range(rng.choice([1,1,2,3])):
        cx=(rng.randrange(L),rng.randrange(L)); r=rng.choice([3,4,4,5,6]); p=rng.randrange(3)
        for x in Lam:
            if gd(sub(x,cx))<=r: ph[x]=p
        if rng.random()<.5:
            p=rng.randrange(3)
            for x in Lam:
                if gd(sub(x,cx))<=r-3: ph[x]=p
    n={x:int(col(x)==ph[x]) for x in box}
    q=rng.choice([0,0.01,0.03,0.08])
    for x in Lam:
        if rng.random()<q: n[x]=1-n[x]
    T=[(i,j,d) for i in range(-m,L+m-1) for j in range(-m,L+m-1) for d in (0,1)]; TS=set(T)
    nt={t:sum(n[v] for v in verts(t)) for t in T}
    bad={t for t in T if nt[t]!=1}
    if not bad: return
    state=tuple(sorted((x,rng.randrange(g)) for x in Lam if n[x]))
    tau={}
    for k in range(3):
        for s in range(g): z=cmath.rect(rng.uniform(.2,1),rng.uniform(0,6.28)); tau[NN[k],s]=z; tau[NN[k+3],s]=z.conjugate()
    flux=rng.choice([0,rng.uniform(0,6.28)]) if mode=='ok' else (1.234 if mode=='fluxplain' else 0)
    amp=lambda y,x,s: tau[sub(x,y),s]*cmath.exp(1j*flux*(y[0]+(x[0]-y[0])/2)*(x[1]-y[1]))
    chi=lambda a,x: (flux*a[0]*x[1] if mode!='fluxplain' else 0)
    todo=set(bad); conts=[]
    while todo:
        t0=todo.pop(); G={t0}; stack=[t0]
        while stack:
            t=stack.pop()
            for v in verts(t):
                for u in tri_at(v):
                    if u in todo: todo.discard(u); G.add(u); stack.append(u)
        conts.append(G)
    st['nested']+=len(conts)>1
    for G in conts:
        V={v for t in G for v in verts(t)}; NV=V|{add(v,e) for v in V for e in NN}
        Fg=sum((nt[t]-1)**2 for t in G); st['cont']+=1; st['minF']=min(st['minF'],len(G))
        # components of the complement
        comp={}; lab=0; phase={}; rest=TS-G; start=(-m,-m,0); order=[start]+list(rest)
        for t0 in order:
            if t0 in comp: continue
            comp[t0]=lab; stack=[t0]
            while stack:
                t=stack.pop()
                for u in nbtri(t):
                    if u in rest and u not in comp: comp[u]=lab; stack.append(u)
            lab+=1
        for t,c in comp.items():
            if any(v in V for v in verts(t)):
                if nt[t]!=1: fail('touching triangle bad')
                p=[col(v) for v in verts(t) if n[v]][0]; phase.setdefault(c,set()).add(p)
        if any(len(phase.get(c,()))!=1 for c in range(lab)): fail('phase of component not unique'); continue
        P={c:next(iter(phase[c])) for c in range(lab)}; ps=P[0]; st['comp']+=lab-1
        frozenV=any(v not in Lam for v in V); st['bdry']+=frozenV
        if frozenV and ps!=0: fail('frozen site in V but p*!=0')
        a={}
        for c in range(lab):
            if P[c]==ps: a[c]=(0,0); continue
            ch=[e for e in NN if (P[c]+col(e))%3==ps]
            if mode=='wrongshift': ch=[e for e in NN if (P[c]+col(e))%3!=ps]
            a[c]=rng.choice(ch); st['shifted']+=1
        cs={}
        for x in big:
            if x in V: continue
            cc={comp[t] for t in tri_at(x) if t in comp}
            if len(cc)!=1: 
                if cc: fail('site in two components')
                continue
            cs[x]=cc.pop()
        for x in big-Lam:
            if x in cs and cs[x]!=0: fail('frozen site not exterior')
        img={}
        for x,c in cs.items():
            if x in NV: continue
            y=add(x,a[c])
            if y in img: fail('collision')
            if c and y not in Lam: fail('image outside')
            if y in V: fail('image in V')
            if y in cs and cs[y]!=c: fail('image left its component')
            img[y]=(x,c); 
            if a[c]!=(0,0): st['images']+=n[x]
        n2={x:(n[img[x][0]] if x in img else int(col(x)==ps)) for x in big}
        if any(n2[x]!=n[x] for x in big-Lam): fail('frozen value changed')
        F=lambda k: sum((sum(k[v] for v in verts(t))-1)**2 for t in T)
        if F(n)-F(n2)!=Fg: fail('F(n)-F(n2)=%d F_g=%d'%(F(n)-F(n2),Fg)); continue
        dN=sum(n.values())-sum(n2.values())
        if Fr(sum(nt[t]-1 for t in G),6)!=dN: fail('dN')
        for t,c in comp.items():  # bad triangles outside are carried one to one
            if nt[t]!=1:
                t2=(t[0]+a[c][0],t[1]+a[c][1],t[2])
                if sum(n2[v] for v in verts(t2))!=nt[t]: fail('bad triangle not carried')
        ref=[(x,rng.randrange(g)) for x in sorted(Lam) if x not in img and col(x)==ps]
        def A(s):  # operator by operator
            k=list(s); sg=1
            for md in [md for md in s if md[0] in NV]:
                i=k.index(md); sg*=(-1)**i; del k[i]
            f=1.0; out=[]
            for (x,sp) in k:
                c=cs[x]; out.append((add(x,a[c]),sp)); f*=cmath.exp(1j*chi(a[c],x))
            s2,o=parity_sort(ref+out); return sg*s2*f,o
        fA,s1=A(state)
        if {x for x,_ in s1}!={x for x in Lam if n2[x]}: fail('Fock string != n2')
        # hopping: every hop not touching N[V] is intertwined with the same amplitude and sign; count of hops inside Ran A equal
        occ={x for x,_ in state}; free=[(x,y) for y in occ-NV for e in NN for x in [add(y,e)] if x in Lam and x not in NV and x not in occ]
        occ2={x for x,_ in s1}; free2=[(x,y) for y in occ2 for e in NN for x in [add(y,e)] if x in Lam and x not in occ2 and x in img and y in img]
        if len(free)!=len(free2): fail('number of inner hops %d %d'%(len(free),len(free2)))
        for (x,y) in free2:
            if img[x][1]!=img[y][1]: fail('hop between components')
        rng.shuffle(free); free.sort(key=lambda b: a[cs[b[1]]]==(0,0))
        for (x,y) in free[:12]:
            s,md,sp=hop(state,x,y); lhsamp=s*amp(y,x,sp); fB,mA=A(md)
            c=cs[y]; X,Y=add(x,a[c]),add(y,a[c]); r=hop(s1,X,Y)
            if r is None or r[1]!=mA: fail('hop image wrong'); continue
            # <A m| T |A n> = conj(fB)*r*amp*fA  must equal <m|T|n>
            if abs(fB.conjugate()*r[0]*amp(Y,X,sp)*fA-lhsamp)>1e-9: fail('amplitude/sign')
            st['hops']+=1; st['hopsShift']+=a[c]!=(0,0)
        M=sum(1 for y in occ for e in NN for x in [add(y,e)] if x in Lam and x not in occ and (x in NV or y in NV))
        st['maxM']=max(st['maxM'],M/Fg)
        rows=[set(),set(),set()]; cnt=[{},{},{}]
        for (i,j,d) in G:
            for k,r in enumerate((i,j,i+j+d)): cnt[k][r]=cnt[k].get(r,0)+1
        st['minrow']=min([st['minrow']]+[v for k in cnt for v in k.values()])
        area=len(G)+sum(1 for t,c in comp.items() if c); st['maxarea']=max(st['maxarea'],area/len(G)**2)
for N in range(COUNT): one()
st={k:(round(v,4) if isinstance(v,float) else v) for k,v in st.items()}
print('RESULT mode',mode,'seed',seed,'configurations',COUNT,st); sys.exit(1 if st['fail'] else 0)

# doubled Fibonacci string net on honeycomb edges (qubits, |1>=tau): real commuting projectors, torus degeneracy, Pauli counts
import numpy as np, itertools
phi=(1+5**.5)/2; d=[1,phi]
def run(six,verbose=True):
    val={0:1,3:phi**-.5,4:1/phi,5:1/phi,6:six}; adm=lambda a,b,c:a+b+c!=1
    def G(a,e1,e2,s,f2,f1):   # faces (a e1 e2),(a f1 f2),(s e1 f1),(s e2 f2)
        return val[a+e1+e2+s+f1+f2] if adm(a,e1,e2) and adm(a,f1,f2) and adm(s,e1,f1) and adm(s,e2,f2) else 0.
    def amp(legs,e,f):        # <f|B_p|e>, B_p=sum_s d_s/D^2 B^s
        t=0
        for s in (0,1):
            p=d[s]/(1+phi**2)
            for i in range(6): p*=(d[e[i]]*d[f[i]])**.5*G(legs[i],e[i-1],e[i],s,f[i],f[i-1])
            t+=p
        return t
    six6=list(itertools.product((0,1),repeat=6))
    # (a) one plaquette, 12 qubits
    M=np.zeros((4096,4096)); idx=lambda l,e:sum(b<<i for i,b in enumerate(l+e))
    for l in six6:
        for e in six6:
            for f in six6: 
                v=amp(l,e,f)
                if v: M[idx(l,f),idx(l,e)]=v
    r1=np.abs(M-M.T).max(); r2=np.abs(M@M-M).max()
    # (b) honeycomb torus 2x2: vertices A(x,y),B(x,y); edges type0 A-B same cell, 1: A(x,y)-B(x-1,y), 2: A(x,y)-B(x,y-1)
    L=2; E=lambda t,x,y:t+3*((x%L)+L*(y%L)); verts=[[E(0,x,y),E(1,x,y),E(2,x,y)] for x in range(L) for y in range(L)]+[[E(0,x,y),E(1,x+1,y),E(2,x,y+1)] for x in range(L) for y in range(L)]
    # hexagon through B(x,y): A(x,y)-B(x,y)-A(x+1,y)-B(x+1,y-1)-A(x+1,y-1)-B(x,y-1)-A(x,y)
    hexs=[([E(0,x,y),E(1,x+1,y),E(2,x+1,y),E(0,x+1,y-1),E(1,x+1,y-1),E(2,x,y)]) for x in range(L) for y in range(L)]
    conf=[c for c in range(4096) if all(sum(c>>q&1 for q in v)!=1 for v in verts)]; pos={c:i for i,c in enumerate(conf)}; Bs=[]
    for h in hexs:
        legs=[]
        for i in range(6):
            v=[v for v in verts if h[i-1] in v and h[i] in v]; assert len(v)==1; legs.append([q for q in v[0] if q not in (h[i-1],h[i])][0])
        assert len(set(h+legs))==12
        m=np.zeros((len(conf),)*2); mask=sum(1<<q for q in h)
        for c in conf:
            l=tuple(c>>q&1 for q in legs); e=tuple(c>>q&1 for q in h)
            for f in six6:
                c2=(c&~mask)|sum(b<<q for b,q in zip(f,h))
                if c2 in pos: m[pos[c2],pos[c]]=amp(l,e,f)
        Bs.append(m)
    run.amp=amp
    comm=max(np.abs(a@b-b@a).max() for a in Bs for b in Bs); P=np.linalg.multi_dot(Bs); return M,r1,r2,comm,np.trace(P),np.abs(P@P-P).max(),len(conf)
M,r1,r2,cm,tr,pp,nc=run(-1/phi**2)
print('symmetric %.1e projector %.1e | torus 2x2: %d allowed states, commutators %.1e, trace of the product %.10f (idempotent %.1e)'%(r1,r2,nc,cm,tr,pp))
g=r1<1e-12 and r2<1e-12 and cm<1e-12 and abs(tr-4)<1e-9
_,a1,a2,a3,a4,_,_=run(+1/phi**2); print('control: sign of the all-tau symbol changed: projector error %.2f, commutator %.2f, trace %.3f'%(a2,a3,a4)); g&=a2>.01
# Pauli expansion of B_p (it vanishes unless the six vertices are allowed)
from collections import Counter
strings=[]
z=np.arange(4096)
for x in range(64):
    xm=x<<6; f=M[z^xm,z].copy()
    for b in range(12):
        f=f.reshape(-1,2,1<<b); f=np.stack([f[:,0]+f[:,1],f[:,0]-f[:,1]],1).reshape(-1)
    f/=4096
    for zz in np.nonzero(np.abs(f)>1e-12)[0]: strings.append((xm,int(zz),f[zz]))
pc=lambda a:bin(a).count('1')
ny=Counter(pc(a&b) for a,b,_ in strings); g&=all(k%2==0 for k in ny); print('Pauli strings of B_p:',len(strings),'number with k factors Y:',dict(sorted(ny.items())),'max body',max(pc(a|b) for a,b,_ in strings),'coefficients from %.1e to %.1e'%(min(abs(c) for *_,c in strings),max(abs(c) for *_,c in strings)))
free=[];ymed=0
for a,b,c in strings:
    y=pc(a&b); body=pc(a|b)
    if body==0: continue
    if y==0: free.append(body)
    else:
        ymed+=1; rest=body-y; free+= [y+rest//2+1,y+rest-rest//2+1]
free+= [3,3]                 # the two vertex terms of a cell (ZZZ; their 1- and 2-body parts are direct)
one=sum(2**(2*((l+1)//2)-2) for l in free if l>2)
def N4(l): return 0 if l<=2 else 4 if l<=4 else 1+N4((l+1)//2+1)+N4(l//2+1)
def dep(l): return 0 if l<=4 else 1+dep((l+1)//2+1)
eco=sum(map(N4,free)); print('Y-mediators per cell',ymed,'Y-free strings',len(free),'longest',max(free),'| one sign-averaged step (order %d): mediators %d, spins 1/2 per cell %d'%(2*((max(free)+1)//2),one,4*(3+ymed+one)))
print('economical: %d halving steps + one 4-letter step: mediators %d, spins 1/2 per cell %d'%(dep(max(free)),eco,4*(3+ymed+eco)))
# (c) local indistinguishability: operators on ONE edge, the 4 hexagons that meet it (2 contain it, 2 touch its ends); outer legs fixed
from scipy.sparse import coo_matrix
_=run(-1/phi**2); amp=run.amp; rng=np.random.default_rng(3); L=6
E=lambda t,x,y:t+3*((x%L)+L*(y%L))
verts=[(E(0,x,y),E(1,x,y),E(2,x,y)) for x in range(L) for y in range(L)]+[(E(0,x,y),E(1,x+1,y),E(2,x,y+1)) for x in range(L) for y in range(L)]
hexs=[(E(0,x,y),E(1,x+1,y),E(2,x+1,y),E(0,x+1,y-1),E(1,x+1,y-1),E(2,x,y)) for x in range(L) for y in range(L)]
q=E(0,2,2); ends=[v for v in verts if q in v]; near=[h for h in hexs if any(e in h for v in ends for e in v)]; near.sort(key=lambda h:q not in h)
assert len(near)==4 and [q in h for h in near]==[1,1,0,0]
inner=sorted(set(sum(near,()))); vs=[v for v in verts if any(e in inner for e in v)]; vs=[v for v in vs if sum(e in inner for e in v)>=2]; legs=sorted({e for v in vs for e in v}-set(inner)); n=len(inner); ix={e:i for i,e in enumerate(inner)}
conf=np.arange(1<<n); tab={(l,e):[(f,amp(l,e,f)) for f in itertools.product((0,1),repeat=6) if amp(l,e,f)] for l in itertools.product((0,1),repeat=6) for e in itertools.product((0,1),repeat=6)}
res={}
bcs=[tuple(int(b) for b in rng.random(len(legs))<pr) for pr in (.3,.5,.6,.7,.8,.9,1.) for _ in range(2)]
for bc in bcs:
    lv=dict(zip(legs,bc)); bit=lambda c,e: (c>>ix[e]&1) if e in ix else np.full(len(c),lv[e]) ; good=np.ones(1<<n,bool)
    for v in vs: good&=sum(bit(conf,e) for e in v)!=1
    C=conf[good]
    if len(C)==0: continue
    pos=-np.ones(1<<n,int); pos[C]=np.arange(len(C)); Bs=[]
    for h in near:
        lg=[[e for e in v if e not in (h[i-1],h[i])][0] for i in range(6) for v in verts if h[i-1] in v and h[i] in v]
        lb=np.array([bit(C,e) for e in lg]).T; eb=np.array([bit(C,e) for e in h]).T; m0=sum(1<<ix[e] for e in h); R=[];Q=[];V=[]
        for k,c in enumerate(C):
            for f,v in tab[tuple(lb[k]),tuple(eb[k])]:
                r=pos[(c&~m0)|sum(b<<ix[e] for b,e in zip(f,h))]
                if r>=0: R.append(r);Q.append(k);V.append(v)
        Bs.append(coo_matrix((V,(R,Q)),shape=(len(C),)*2).tocsr())
    n0=(C>>ix[q]&1).astype(float); fl=pos[C^(1<<ix[q])]
    ops={'number of tau':lambda v:n0*v,'flip':lambda v:np.where(fl>=0,v[fl],0.)}
    for tag,hs in (('4 hexagons',Bs),('CONTROL: only the 2 hexagons containing it',Bs[:2])):
        def P(v):
            for B in hs: v=B@v
            return v
        for name,A in ops.items():
            for _ in range(2):
                v=P(rng.normal(size=len(C))); nv=v@v
                if nv<1e-9: continue
                w=P(A(v)); o=v@w/nv; res.setdefault((tag,name),[]).append((o,np.linalg.norm(w-o*v)/nv**.5,len(C)))
print('edge with its neighbourhood: %d inner edges, %d outer legs, random boundary conditions with ground states: %d'%(n,len(legs),len(res['4 hexagons','flip'])//2))
for (tag,name),r in res.items():
    lo,hi,er=min(x[0] for x in r),max(x[0] for x in r),max(x[1] for x in r); print('  %-43s %-14s P A P = w P: w in [%.10f, %.10f], error %.1e'%(tag,name,lo,hi,er))
    if tag[0]=='4': g&=hi-lo<1e-11 and er<1e-11
    elif name=='flip': g&=er>.01
print('RESULT','ALL PASS' if g else 'FAILURE')

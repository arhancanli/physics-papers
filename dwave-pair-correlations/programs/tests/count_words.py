# Brute-force test of the resummation (3.10)-(3.13) and of the count (3.12). Written by an AI system that had no part in the paper.
import itertools, math, random, sys, resource
import numpy as np
sys.setrecursionlimit(10000)
O,t,s,T=0,1,2,3
CH={O:-1,t:0,s:0,T:1}
# ---------- one bond: 16 states (x,y). Folded vectors from the definition (3.5)
r2=1/math.sqrt(2)
uu,ud,du,dd=np.eye(4)            # basis |S1 S2>
fold=np.array([dd, r2*(ud+du), 1j*r2*(ud-du), uu])          # rows: O,t,s,T
Sp=np.array([[0,1],[0,0]],float); I2=np.eye(2); Sz=np.diag([.5,-.5])
def F_bond(rng):
    """W real symmetric on two spins, commuting with S^z; F=W(1)+W(2) in the folded basis: dict (u,v)->F(v,u)"""
    a,b,c,d,e=[rng.uniform(-1,1) for _ in range(5)]
    W=np.array([[a,0,0,0],[0,b,e,0],[0,e,c,0],[0,0,0,d]])     # basis uu,ud,du,dd of (x,y)
    W4=W.reshape(2,2,2,2)                                    # x'y',xy
    idx=np.zeros((16,16),complex)
    # two-copy basis at a site: |S1S2>, index 2*S1+S2 ; bond: site x (S1x,S2x), site y
    I=np.eye(2)
    F=np.einsum('acbd,eg,fh->aecfbgdh',W4.transpose(0,1,2,3).reshape(2,2,2,2),I,I) if False else None
    M=np.zeros((2,)*8)
    for x1,x2,y1,y2,p1,p2,q1,q2 in itertools.product(range(2),repeat=8):   # (x1x2y1y2)' <- (p1p2q1q2)
        v=0.
        if x2==p2 and y2==q2: v+=W4[x1,y1,p1,q1]
        if x1==p1 and y1==q1: v+=W4[x2,y2,p2,q2]
        M[x1,x2,y1,y2,p1,p2,q1,q2]=v
    M=M.reshape(16,16); B=np.kron(fold,fold)                 # rows = folded vectors (x,y)
    G=B.conj()@M@B.T
    assert abs(G.imag).max()<1e-12 and abs(G-G.T).max()<1e-12
    return G.real
def hops(c,x,y):
    """list of (new config on the bond, type, sign of the angle phi_xy). P+_x P-_y has e^{+i phi}, Q+_x Q-_y e^{-i phi} (oriented x->y)."""
    out=[]; up={'P':{O:t,t:T},'Q':{O:s,s:T}}; dn={'P':{t:O,T:t},'Q':{s:O,T:s}}
    a,b=c
    for k,sg in (('P',1),('Q',-1)):
        if a in up[k] and b in dn[k]: out.append(((up[k][a],dn[k][b]),k+'+',sg))
        if a in dn[k] and b in up[k]: out.append(((dn[k][a],up[k][b]),k+'-',-sg))
    return out
# fixed paths inside a bond (shortest, hops; one exchange for ts<->st)
PATH={}
for u in itertools.product(range(4),repeat=2):
    PATH[(u,u)]=()
    lev=[(u,())]; seen={u}
    while lev:
        nx=[]
        for c,p in lev:
            for v,k,sg in hops(c,0,1):
                if v not in seen: seen.add(v); PATH[(u,v)]=p+(k,); nx.append((v,p+(k,)))
        lev=nx
PATH[((t,s),(s,t))]=('S',); PATH[((s,t),(t,s))]=('S',)
FLIP={(t,t):(s,s),(s,s):(t,t)}
class Model:
    def __init__(self,n,bonds,g,F,phi=None): self.n=n; self.b=bonds; self.g=g; self.F=F; self.phi=phi or [0.]*len(bonds)
    def base(self,c):            # base letters possible in configuration c: (bond,kind,new c,value,angle)
        out=[]
        for i,(x,y) in enumerate(self.b):
            for v,k,sg in hops((c[x],c[y]),x,y):
                d=list(c); d[x],d[y]=v; out.append((i,k,tuple(d),1.,sg*self.phi[i]))
            if {c[x],c[y]}=={t,s}:
                d=list(c); d[x],d[y]=c[y],c[x]; out.append((i,'S',tuple(d),self.g,0.))
            w=self.g*(1+CH[c[x]]*CH[c[y]])
            if w: out.append((i,'D',c,w,0.))
        return out
    def other(self,c,i):         # other letters on bond i in configuration c: (new pair,value,path)
        x,y=self.b[i]; u=(c[x],c[y]); out=[]
        if u in FLIP: out.append((FLIP[u],-self.g,PATH[(u,FLIP[u])]))
        for v in itertools.product(range(4),repeat=2):
            f=self.F[i][4*v[0]+v[1],4*u[0]+u[1]]
            if abs(f)>1e-14: out.append((v,-f,PATH[(u,v)]))
        return out
    def apply(self,vec):          # M = sum of all letters, from the letters
        r={}
        for c,z in vec.items():
            for i,k,d,w,a in self.base(c): r[d]=r.get(d,0)+z*w*np.exp(1j*a)
            for i,(x,y) in enumerate(self.b):
                for v,w,p in self.other(c,i):
                    d=list(c); d[x],d[y]=v; r[tuple(d)]=r.get(tuple(d),0)+z*w
        return r
    def dense(self):              # M_phi = -K[phi]+3 g V-type constant (g per bond), from the spin operators of (3.3)
        n=self.n; N=2*n; d=2**N
        def op(A,site,cp): 
            L=[I2]*N; L[2*site+cp]=A; m=np.eye(1)
            for q in L: m=np.kron(m,q)
            return m
        M=np.zeros((d,d),complex)
        for i,(x,y) in enumerate(self.b):
            Pp=lambda z:(op(Sp,z,0)+op(Sp,z,1))*r2
            Qp=lambda z:1j*(op(Sp,z,0)-op(Sp,z,1))*r2
            e=np.exp(1j*self.phi[i])
            for a,b,ph in ((x,y,e),(y,x,e.conjugate())): M+=ph*Pp(a)@Pp(b).conj().T+ph.conjugate()*Qp(a)@Qp(b).conj().T
            for cp in (0,1): M+=2*self.g*op(Sz,x,cp)@op(Sz,y,cp)
            M+=self.g*np.eye(d)
            # F on the bond: back from folded to spins
            B=np.kron(fold,fold); Fs=B.T@self.F[i]@B.conj()     # 16x16 on (x1x2y1y2)
            Fs=Fs.reshape((2,)*8)
            perm=[2*x,2*x+1,2*y,2*y+1]; rest=[q for q in range(N) if q not in perm]
            full=np.kron(Fs.reshape(16,16),np.eye(2**(N-4))).reshape((2,)*(2*N))
            order=perm+rest; inv=[order.index(q) for q in range(N)]
            M-=full.transpose(inv+[N+q for q in inv]).reshape(d,d)
        B=np.eye(1)
        for _ in range(n): B=np.kron(B,fold)
        return B.conj()@M@B.T
def connected_sets(n,bonds):
    out=[]
    for k in range(2,n+1):
        for V in itertools.combinations(range(n),k):
            S={V[0]}; ch=True
            while ch:
                ch=False
                for x,y in bonds:
                    if x in V and y in V and ((x in S)!=(y in S)): S|={x,y}; ch=True
            if len(S)==k: out.append(frozenset(V))
    return out
SIZE={'flip':2}
def words_onto(mod,V,c0,W0,maxlen,msize=None,want=None):
    """all words w (>=1 other letter) with supports connected, union V, whose rerouting is W0 (list of (bond,kind)) starting from c0 (config on all sites, only V is used).
       yields (len w, k, product ratio, removed angle). A letter is an ordered insertion: brute force over all sequences."""
    Vb=[i for i,(x,y) in enumerate(mod.b) if x in V and y in V]; res=[]
    m=len(W0)
    def rec(pos,c,L,k,rat,ang,used,size):
        if L>maxlen or (msize is not None and size>=msize): return
        if pos==m and k>0:
            # supports connected with union V?
            S=set(); 
            if used:
                es=[mod.b[i] for i in used]; S=set(es[0]); ch=True
                while ch:
                    ch=False
                    for x,y in es:
                        if (x in S or y in S) and not (x in S and y in S): S|={x,y}; ch=True
            if S==V: res.append((L,k,rat,ang))
        if pos<m:
            i,kd=W0[pos]
            for j,k2,d,w,a in mod.base(c):
                if j==i and k2==kd: rec(pos+1,d,L+1,k,rat,ang,used|{i},size+1)
        for i in Vb:
            x,y=mod.b[i]
            for v,w,p in mod.other(c,i):
                l=len(p)
                if pos+l<=m and all(W0[pos+q]==(i,p[q]) for q in range(l)):
                    # value and angle of the path at the present configuration
                    d=c; val=1.; an=0.
                    for q in range(l):
                        for j,k2,d2,w2,a2 in mod.base(d):
                            if j==i and k2==p[q]: dd2=d2; val*=w2; an+=a2
                        d=dd2
                    e=list(c); e[x],e[y]=v
                    assert tuple(e)==d
                    rec(pos+l,d,L+1,k+1,rat*w/val,ang+an,used|{i},size+2)
    rec(0,c0,0,0,1.,0.,frozenset(),0)
    return res
def restrict(mod,V,W0):
    out=[]
    for i,k in W0:
        x,y=mod.b[i]; a=(x in V); b=(y in V)
        if a!=b: return None
        if a: out.append((i,k))
    return out
def families(sets):
    out=[()]
    for V in sets: out+= [f+(V,) for f in out if all(not(V&U) for U in f)]
    return out
def identity_test(name,n,bonds,g,seed,order,starts):
    rng=random.Random(seed); F=[F_bond(rng)*0.7 for _ in bonds]; phi=[rng.uniform(-1,1) for _ in bonds]
    mod=Model(n,bonds,g,F,phi)
    # letters against the spin operators
    D=mod.dense(); idx=lambda c:sum(l*4**(n-1-i) for i,l in enumerate(c)); worst=0
    for c in itertools.product(range(4),repeat=n):
        r=mod.apply({c:1.}); col=np.zeros(4**n,complex)
        for d,z in r.items(): col[idx(d)]=z
        worst=max(worst,abs(col-D[:,idx(c)]).max())
    sets=connected_sets(n,bonds); fam=families(sets); dev=0; nw=0; npol=0
    for a in starts:
        ex=[{a:1.}]
        for q in range(order): ex.append({c:z/(q+1) for c,z in mod.apply(ex[-1]).items()})
        tot=[{} for _ in range(order+1)]; cache={}
        def poly(V,W):       # polymer weight as polynomial in the number of letters of w: dict len(w)->sum
            key=(V,tuple(W)); 
            if key not in cache:
                r={}
                for L,k,rat,ang in words_onto(mod,V,a,W,order): r[L]=r.get(L,0)+math.factorial(len(W))/math.factorial(L)*rat*np.exp(-1j*ang)
                cache[key]=r
            return cache[key]
        def go(c,W,val):
            nonlocal nw,npol
            nw+=1; m=len(W)
            for f in fam:
                Rs=[restrict(mod,V,W) for V in f]
                if any(R is None for R in Rs): continue
                inner=sum(len(R) for R in Rs); p={m-inner:val/math.factorial(m)}
                for V,R in zip(f,Rs):
                    q=poly(V,R); npol+=1; p2={}
                    for x,z in p.items():
                        for L,w in q.items():
                            if x+L<=order: p2[x+L]=p2.get(x+L,0)+z*w
                    p=p2
                    if not p: break
                for L,z in p.items():
                    if L<=order: tot[L][c]=tot[L].get(c,0)+z
            if m<2*order:
                for i,k,d,w,an in mod.base(c): go(d,W+[(i,k)],val*w*np.exp(1j*an))
        go(a,[],1.)
        for q in range(order+1):
            for c in set(ex[q])|set(tot[q]): dev=max(dev,abs(ex[q].get(c,0)-tot[q].get(c,0)))
    print(f"{name}: letters against spin operators {worst:.1e}; resummation up to order {order}: base words {nw}, polymers used {npol}, largest deviation {dev:.1e}",flush=True)
    return worst<1e-11 and dev<1e-10
def count_test(name,n,bonds,g,eps,ms,tau,trials,seed):
    """(3.12) for fixed w_0, separately for each number k of inserted letters: the exact sum over all V containing x and all words of size < ms
       must be <= kappa^k, kappa = (bonds) x (places) x [flips: g (ms/tau); matrix elements: 3 lengths x max |F| x max(ms/tau,1/g)] (the count of the text for this cluster).
       Control: the same without the factor for the places must fail for words concentrated on one bond."""
    rng=random.Random(seed); sets=connected_sets(n,bonds); worst={}; ctl=0; nb=len(bonds)
    for tr in range(trials):
        F=[F_bond(rng) for _ in bonds]
        F=[f*eps/max(1e-9,abs(f).max()) for f in F]; mod=Model(n,bonds,g,F)
        mode=tr%4
        c=tuple(rng.choice((t,s)) if mode in (0,3) else rng.randrange(4) for _ in range(n)); W=[]
        if mode==3: c=(t,t)+c[2:]
        a=c; Lw=rng.randrange(ms//2,ms) if mode!=0 else rng.randrange(0,ms); hot=0 if mode==3 else rng.randrange(nb)
        for q in range(Lw):
            L=mod.base(c)
            if mode==1: L=[l for l in L if l[0]==hot] or L                      # all letters on one bond
            if mode==2: L=[l for l in L if l[1]!='D'] or L                      # hops only, shared bonds
            if mode==3: L=[l for l in L if l[0]==hot and l[1]!='D' and (q%2==0 or l[2]!=prev)] or L   # tt->TO->ss->TO->tt ... : as many removable paths as possible
            if not L: break
            prev=c; i,k,d,w,an=rng.choice(L); W.append((i,k)); c=d
        lhs={}
        for V in sets:
            R=restrict(mod,V,W)
            if R is None: continue
            for L,k,rat,ang in words_onto(mod,V,a,R,ms,ms):
                z=tau**(L-len(R))*math.factorial(len(R))/math.factorial(L)*abs(rat)
                for x in V: lhs[(k,x)]=lhs.get((k,x),0)+z
        one=g*(ms/tau)+3*eps*max(ms/tau,1/g); kap=nb*ms*one
        for (k,x),z in lhs.items():
            q=(z/kap**k)**(1/k)
            if q>worst.get(k,0): worst[k]=q
            ctl=max(ctl,z/(nb*one)**k)
    print(f"{name}: m*={ms} tau={tau} g={g} eps={eps}: {trials} words w_0; (exact sum/kappa^k)^(1/k) for k inserted letters: "+", ".join(f"k={k}: {q:.3f}" for k,q in sorted(worst.items()))+f"; control without the places: {ctl:.2f}",flush=True)
    return max(worst.values())<1
ok=True
ok&=identity_test("path of 3",3,[(0,1),(1,2)],0.8,1,3,[(t,t,s),(T,O,t),(s,s,t)])
ok&=identity_test("path of 4 (two disjoint polymers in one slot)",4,[(0,1),(1,2),(2,3)],0.8,2,2,[(t,t,s,s),(T,O,t,t),(t,s,s,s)])
ok&=identity_test("ring of 4",4,[(0,1),(1,2),(2,3),(3,0)],0.6,3,2,[(t,t,s,s),(t,s,t,s),(T,O,s,s)])
ok&=count_test("count, one bond",2,[(0,1)],0.05,0.003,9,0.3,200,4)
ok&=count_test("count, path of 4",4,[(i,i+1) for i in range(3)],0.05,0.01,8,0.3,80,5)
ok&=count_test("count, ring of 4, tiny slot",4,[(0,1),(1,2),(2,3),(3,0)],0.02,0.002,7,0.05,60,6)
ok&=count_test("count, star of 4 bonds",5,[(0,1),(0,2),(0,3),(0,4)],0.05,0.05,6,0.2,60,7)
print("max memory MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)
print("RESULT count_words","OK" if ok else "FAILED")
sys.exit(0 if ok else 1)

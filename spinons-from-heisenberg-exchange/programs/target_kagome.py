# Target T on the kagome lattice: one spin 1/2 and one arrow qubit on every site. Sites = edges e=(v,w) of a trivalent graph (triangles = vertices).
# arrow bit 0: spin belongs to triangle v, 1: to w. In-degree even at every triangle; two arrows in -> singlet of the two spins (fixed orientation).
# W_h flips the arrows of a face. Integer arithmetic, sparse vectors as dictionaries. usage: target_kagome.py [orient]
import sys, random, itertools, resource
from math import comb
ctl=len(sys.argv)>1
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
class G:
    def __init__(s,V,E,F):
        s.V,s.E,s.F=V,E,F; s.inc=[[] for _ in range(V)]
        for k,(v,w) in enumerate(E): s.inc[v].append((k,0)); s.inc[w].append((k,1))
        assert all(len(x)==3 for x in s.inc)
        s.fv=[sorted({v for e in f for v in E[e]}) for f in F]; s.m=[sum(1<<e for e in f) for f in F]
        s.legs=[[(e,b) for v in s.fv[i] for (e,b) in s.inc[v] if e not in f] for i,f in enumerate(F)]
    def ins(s,a,v): return [e for e,b in s.inc[v] if (a>>e&1)==b]
    def pairs(s,a,vs,flip=False):
        out=[]
        for v in vs:
            z=s.ins(a,v)
            if len(z)%2: return None
            if z:
                x,y=z
                if flip and v%2==0 and s.inc[v][0][0] not in z: x,y=y,x
                out.append((x,y))
        return out
    def project(s,sg,c,A):           # <D(A)| ; returns base with the paired spins set to 0
        for a,b in A:
            x,y=sg>>a&1,sg>>b&1
            if x==y: return sg,0
            if y: c=-c
            sg&=~(1<<a)&~(1<<b)
        return sg,c
    def W(s,h,vec,scale,flip=False,do_flip=True):
        out={}; m=s.m[h] if do_flip else 0
        for (a,sg),c in vec.items():
            A=s.pairs(a,s.fv[h],flip)
            if A is None: continue
            B=s.pairs(a^m,s.fv[h],flip); base,c=s.project(sg,c,A)
            if not c: continue
            k=len(A); assert len(B)==k<=scale and {x for p in A for x in p}=={x for p in B for x in p}
            r=[(base,c*2**(scale-k))]
            for p,q in B: r=[(t|1<<p,z) for t,z in r]+[(t|1<<q,-z) for t,z in r]
            for t,z in r:
                key=(a^m,t); u=out.get(key,0)+z
                if u: out[key]=u
                else: out.pop(key,None)
        return out
    def refl(s,h,a):                 # disjoint swaps R and sign with R D(a) = sign D(a+h); for odd legs the last leg is switched first
        L=s.legs[h]; n=sum((a>>e&1)==b for e,b in L)
        if (n+len(s.F[h]))%2: a^=1<<L[-1][0]
        lb=tuple(a>>e&1 for e,_ in L)
        if not hasattr(s,'cache'): s.cache={}
        if (h,lb) in s.cache: return s.cache[h,lb]
        a=sum(x<<e for x,(e,_) in zip(lb,L))             # only the legs matter: take one of the two face configurations that are even at all triangles
        for t in range(2**len(s.F[h])):
            a1=a|sum(1<<e for i,e in enumerate(s.F[h]) if t>>i&1)
            if s.pairs(a1,s.fv[h]) is not None: a=a1; break
        A,B=s.pairs(a,s.fv[h]),s.pairs(a^s.m[h],s.fv[h]); pa,pb={},{}
        for x,y in A: pa[x]=y;pa[y]=x
        for x,y in B: pb[x]=y;pb[y]=x
        start=min(pa,key=lambda x:(x not in s.F[h],x)); cyc=[start]; 
        while True:
            y=pa[cyc[-1]]; cyc.append(y); z=pb[y]
            if z==start: break
            cyc.append(z)
        assert len(cyc)==len(pa)     # a single loop
        M=len(cyc); sw=[(cyc[i],cyc[M-i]) for i in range(1,M//2)]; perm={x:x for x in cyc}
        for x,y in sw: perm[x]=y;perm[y]=x
        bo={p:1 for p in B}; sg=1
        for x,y in A: sg*= 1 if (perm[x],perm[y]) in bo else -1; assert (perm[x],perm[y]) in bo or (perm[y],perm[x]) in bo
        s.cache[h,lb]=(sw,sg); return sw,sg
    def Wt(s,h,vec):                 # the involution: X on the face, controlled by the legs only: sign * swaps
        out={}
        for (a,sg),c in vec.items():
            sw,sn=s.refl(h,a)
            for x,y in sw:
                if (sg>>x&1)!=(sg>>y&1): sg^=1<<x|1<<y
            key=(a^s.m[h],sg); out[key]=out.get(key,0)+sn*c
        return out
def rank2(rows):
    r=0; rows=list(rows)
    while rows:
        a=rows.pop()
        if a: r+=1; l=a&-a; rows=[b^a if b&l else b for b in rows]
    return r
def kagome(L,M):
    c=lambda x,y:(x%L)+L*(y%M); E=[];I={}
    for y in range(M):
        for x in range(L):
            for n,w in (('z',c(x,y)),('x',c(x-1,y)),('y',c(x,y-1))): I[n,c(x,y)]=len(E);E.append((2*c(x,y),2*w+1))
    F=[[I['z',c(x,y)],I['y',c(x,y)],I['x',c(x+1,y-1)],I['z',c(x+1,y-1)],I['y',c(x+1,y)],I['x',c(x+1,y)]] for y in range(M) for x in range(L)]
    return G(2*L*M,E,F)
def same(u,v,f=1): return {k:z*f for k,z in u.items()}==v
if __name__=='__main__':
    random.seed(5); bad=0
    g=G(4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[[0,1,3],[0,2,4],[1,2,5],[3,4,5]]); n=nz=b=b2=0
    for a in range(64):
        for sg in range(64):
            v={(a,sg):1}
            for p in range(4):
                w=g.W(p,v,3); b2+= not same(g.Wt(p,g.W(p,v,3,do_flip=False)),w)          # W~ Pi = W
                b2+= g.Wt(p,g.Wt(p,v))!=v                                                  # W~^2 = 1
                b2+= not same(g.W(p,g.Wt(p,v),3,do_flip=False),w)                          # Pi W~ = W
                for q in range(p):
                    x=g.W(p,g.W(q,v,3),3,ctl); y=g.W(q,g.W(p,v,3,ctl),3); n+=1; nz+=bool(x); b+=x!=y
    print('K4, every basis state: commutators',n,'nonzero',nz,'bad',b,'; W~ bad',b2); bad+=b+b2
    for L,M in ((3,4),(4,4),(5,4)):
        g=kagome(L,M); N=L*M; assert all(len(v)==6 and len({e for e,_ in l})==6 for v,l in zip(g.fv,g.legs)); cnt=nz=b=b2=0
        star=[sum(1<<e for e,_ in g.inc[v]) for v in range(g.V)]
        # solution with even in-degree: start from all arrows 0 (in-degree 3 at A, 0 at B) and repair along a walk through the graph
        a0=0
        odd=[v for v in range(g.V) if len(g.ins(a0,v))%2]
        from collections import deque
        while odd:
            s0=odd[0]; prev={s0:None}; dq=deque([s0])
            while dq:
                v=dq.popleft()
                if v!=s0 and v in odd: break
                for e,_ in g.inc[v]:
                    w=g.E[e][0]+g.E[e][1]-v
                    if w not in prev: prev[w]=(v,e); dq.append(w)
            while prev[v]: v,e=prev[v]; a0^=1<<e
            odd=[v for v in range(g.V) if len(g.ins(a0,v))%2]
        for t in range(60):
            p=random.randrange(N); q=random.choice([r for r in range(N) if r!=p and set(g.fv[r])&set(g.fv[p])]); a=a0
            for m in g.m:
                if random.random()<.5: a^=m
            if t%5==4: a^=1<<random.randrange(3*N)
            sg=random.getrandbits(3*N)
            for r in (p,q,p,q) if t%5!=3 else (p,):
                for x,y in g.pairs(a,g.fv[r]) or []:
                    if (sg>>x&1)==(sg>>y&1): sg^=1<<y
            v={(a,sg):1}; x=g.W(p,g.W(q,v,6),6,ctl); y=g.W(q,g.W(p,v,6,ctl),6); cnt+=1; nz+=bool(x); b+=x!=y
            b2+= not same(g.Wt(p,g.W(p,v,6,do_flip=False)),g.W(p,v,6)); b2+=g.Wt(p,g.Wt(p,v))!=v; b2+= not same(g.W(p,g.Wt(p,v),6,do_flip=False),g.W(p,v,6))
        print('kagome',L,M,'pairs',cnt,'nonzero',nz,'bad',b,'; W~ bad',b2,'; ground states 2^',3*N-rank2(star)-rank2(g.m),' real spins per cell 3'); bad+=b+b2
    g=kagome(3,3); star=[sum(1<<e for e,_ in g.inc[v]) for v in range(18)]; print('3 x 3 (27 spins): even in-degree everywhere impossible:',sum(len(g.ins(0,v)) for v in range(18))%2==1)
    # counting the magnet: strings of one face and of the two triangles, halvings, mediators
    g=kagome(4,4); sets=set(); nsw={}
    for mu in range(32):
        a=0
        for i,(e,bb) in enumerate(g.legs[0]): 
            want=(mu>>i&1)==0 if i<5 else True      # leg i points in iff bit i of mu is 0
            if want!=((a>>e&1)==bb): a^=1<<e
        sw,sn=g.refl(0,a); sets.add(tuple(sorted(sw))); nsw[len(sw)]=nsw.get(len(sw),0)+1
    from functools import lru_cache
    @lru_cache(None)
    def med(l,k):                    # (mediators of halvings, mediators of order four, rounds) below a string with l Pauli letters, k swaps
        if k<=1 and l+k<=3: return (0, 0 if (k==0 and l<=2) or (k==1 and l==0) else 4, 0)
        k1=(k+1)//2; n=l+k; n1=(n+1)//2; l1=min(l,max(0,n1-k1)); l2,k2=l-l1,k-k1
        A,B=med(l1+1,k1),med(l2+1,k2); return (1+A[0]+B[0],A[1]+B[1],1+max(A[2],B[2]))
    tot=[1,0,0]; c=0                 # one mediator splits W~ = X^6 * S
    x6=med(7,0); tot=[1+x6[0],x6[1],1+x6[2]]
    for k,num in nsw.items():
        for z in range(6):
            r=med(z+1,k); c+=num*comb(5,z); tot[0]+=num*comb(5,z)*r[0]; tot[1]+=num*comb(5,z)*r[1]; tot[2]=max(tot[2],1+r[2])
    tri=2*(med(3,0)[1]+3*(2*med(1,1)[1]+med(2,1)[1]))
    q=3+tot[0]+tot[1]+tri
    print('distinct swap sets',len(sets),'swaps:count',nsw,'strings of S',c,'; mediators: halving',tot[0],'order four',tot[1]+tri,'; rounds of order two',tot[2])
    print('qubits per cell',q,'-> spins 1/2 per cell of the magnet: 3 + 4 *',q,'=',3+4*q,'(odd)')
    print('TOTAL bad',bad,'peak MB %.0f'%peak())

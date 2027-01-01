"""operators.py  second program, written separately: matrices on K4 (4 triangles, 6 sites, 6 arrows), pair creation operators instead of spin tables.
1 one-site identity and Gamma_D on all basis states, all D   2 order two on 4 sites
3 strings: four paths give one vector, hole state, disc operators   4 exchange signs   controls must fail"""
import numpy as np, scipy.sparse as sp, itertools, resource, sys
bad=0; rng=np.random.default_rng(3)
def rep(n,ok,i=''):
    global bad; bad+=(not ok); print('ok   ' if ok else 'BAD  ',n,i,flush=True)
def jw(M):
    Z=sp.diags([1.,-1.]); a=sp.csr_matrix([[0,1.],[0,0]]); I=sp.identity(2); r=[]
    for m in range(M):
        x=sp.identity(1)
        for k in range(M): x=sp.kron(x,Z if k<m else a if k==m else I,format='csr')
        r.append(x.tocsr())
    return r
def part2():
    n=4; c=jw(8); D=256; I=sp.identity(D,format='csr'); nn=[c[2*i].T@c[2*i]+c[2*i+1].T@c[2*i+1] for i in range(n)]
    K=sum((x-I)@(x-I) for x in nn).diagonal()/2; P=sp.diags((K==0)*1.); Kin=sp.diags(np.where(K>0,1/np.where(K>0,K,1),0))
    t=rng.uniform(.2,1.,(n,n)); V=sp.csr_matrix((D,D)); H=sp.csr_matrix((D,D))
    def S(i): u,d=c[2*i],c[2*i+1]; return [(u.T@d+d.T@u)/2,-1j*(u.T@d-d.T@u)/2,(u.T@u-d.T@d)/2]
    for i in range(n):
        for j in range(i):
            for s in (0,1): h=c[2*i+s].T@c[2*j+s]; V=V+t[i,j]*(h+h.T)
            H=H+t[i,j]**2*(4*sum(a@b for a,b in zip(S(i),S(j)))-I)
    e=abs(-P@V@Kin@V@P-P@H@P).max(); rep('2 -P V K^-1 V P = sum t^2(4 S.S - 1)',e<1e-12 and abs(P@V@P).max()<1e-12,e)
    rep('2 control: half of it fails',abs(-P@V@Kin@V@P-P@H@P/2).max()>.1)
    third=abs(P@V@Kin@V@Kin@V@P).max(); rep('2 order three vanishes for real hopping',third<1e-12,third)
part2()
E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; c=jw(12); cd=[x.T.tocsr() for x in c]; F=4096
occ=np.array([(x.T@x).diagonal() for x in c]); nsite=occ[0::2]+occ[1::2]; sz=(occ[0::2]-occ[1::2])/2
into=lambda a,e:E[e][a>>e&1]
I=lambda a,v:[e for e in range(6) if into(a,e)==v]
ok=True; ctl=0
for D in range(16):
    for a in range(64):
        cnt=[e for e in range(6) if D>>into(a,e)&1]
        two=2*sum(sz[e] for e in cnt) if cnt else np.zeros(F); q=sum(nsite[e]-1 for e in cnt) if cnt else np.zeros(F)
        g=(-1.)**np.rint(two+q); ok&=bool(np.all(g==(-1.)**sum(len(I(a,v)) for v in range(4) if D>>v&1))); ctl+=int(np.sum((-1.)**np.rint(two)!=g))
rep('1 Gamma_D = product of (-1)^n_v, all 2^18 basis states, all D',ok); rep('1 control: full turn alone is not',ctl>10**5,ctl)
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def pair(p,q): return (cd[2*p]@cd[2*q+1]-cd[2*p+1]@cd[2*q])/np.sqrt(2)
def B(a,vs,slot):                           # creation operator of the canonical state at the triangles vs; slot {v: spin}
    op=sp.identity(F,format='csr'); order=[]
    for v in vs:
        i=sorted(I(a,v)); f=i.pop() if len(i)%2 else None
        if i: op=op@pair(*i); order+=i
        if f is not None: op=op@cd[2*f+slot[v]]; order.append(f)
    return sgn(order)*op
vac=np.zeros(F); vac[0]=1; zero=lambda:np.zeros((64,F))
def full(odd):
    s=zero(); pats=[a for a in range(64) if all(len(I(a,v))%2==(v in odd) for v in range(4))]
    for a in pats: s[a]=B(a,range(4),odd)@vac
    return s/np.sqrt(len(pats))
def string(s,g,src,dst,chi=None):           # src=[] : creates chi[sx,sy] at dst; else carries the spins src -> dst
    vs=sorted({v for e in g for v in E[e]}|set(src)|set(dst)); fl=sum(1<<e for e in g); o=zero()
    for a in range(64):
        if any(len(I(a,v))%2!=(v in src) for v in vs) or not s[a].any(): continue
        if src:
            for sl in itertools.product((0,1),repeat=len(src)): o[a^fl]+=B(a^fl,vs,dict(zip(dst,sl)))@(B(a,vs,dict(zip(src,sl))).T@s[a])
        else:
            w=B(a,vs,{}).T@s[a]
            for sl in itertools.product((0,1),repeat=2):
                if chi[sl]: o[a^fl]+=chi[sl]*(B(a^fl,vs,dict(zip(dst,sl)))@w)
    return o
eid=lambda a,b:E.index((min(a,b),max(a,b)))
def O(s,x,m,dag):
    o=zero()
    for a in range(64):
        i=I(a,x)
        if len(i)%2: o[a]=(cd if dag else c)[2*max(i)+m]@s[a]
    return o
n2=np.linalg.norm; Om=full({}); chi=np.array([[0,1.],[0,0]])
P1=[string(Om,g,[],[0,1],chi) for g in ([eid(0,1)],[eid(0,2),eid(2,1)],[eid(0,3),eid(3,1)],[eid(0,2),eid(2,3),eid(3,1)])]
rep('3 four paths from 0 to 1 give the same state, equal to the orbit sum',max(n2(p-P1[0]) for p in P1)<1e-12 and n2(P1[0]-full({0:0,1:1}))<1e-12 and abs(n2(P1[0])-1)<1e-12)
mod=Om.copy(); mod[[a for a in range(64) if a&1]]*=-1
P2=[string(mod,g,[],[0,1],chi) for g in ([eid(0,1)],[eid(0,2),eid(2,1)])]; rep('3 control: with a flux in the way the paths differ',n2(P2[0]-P2[1])>.5)
h=O(full({0:0,1:1}),0,0,False); SD={}
for D in ([0],[1],[0,2],[1,3],[0,2,3]):
    z=0;q=0
    for a in range(64):
        ct=[e for v in D for e in I(a,v)]; z+=n2((sum(sz[e] for e in ct) if ct else 0)*h[a]-(-.5 if 1 in D else 0)*h[a]); q+=n2((sum(nsite[e]-1 for e in ct) if ct else 0)*h[a]-(-1 if 0 in D else 0)*h[a])
    SD[tuple(D)]=float(max(z,q))
rep('3 hole state: disc charge -1 spin 0 at x, charge 0 spin 1/2 at y',abs(n2(h)-1)<1e-12 and max(SD.values())<1e-12,SD)
def hop(s,to,fr,kind,vis):
    nxt={1:2,2:3,3:1}; leg=to if fr==0 else fr
    if kind!='s': s=O(s,fr,0 if kind=='h' else 1,kind=='h')
    if vis: z=eid(0,nxt[leg]); s=np.array([x*(1-2*(a>>z&1)) for a,x in enumerate(s)])
    s=string(s,[eid(to,fr)],[fr],[to])
    return s if kind=='s' else O(s,to,0 if kind=='h' else 1,kind=='d')
res={}
for kind in 'shd':
    for vis in (0,1):
        s=full({1:0,3:0})
        if kind!='s': s=O(O(s,1,0 if kind=='h' else 1,kind=='d'),3,0 if kind=='h' else 1,kind=='d')
        A=hop(hop(hop(s,0,1,kind,vis),2,0,kind,vis),0,3,kind,vis); C=hop(hop(hop(s,0,3,kind,vis),2,0,kind,vis),0,1,kind,vis)
        r=float((A*C).sum()/(C*C).sum()); res[kind+str(vis)]=(round(r,9) if n2(A-r*C)<1e-9 and n2(C)>.1 else None)
rep('4 exchange signs: spinon +,-  holon -,+  doublon -,+',res=={'s0':1,'s1':-1,'h0':-1,'h1':1,'d0':-1,'d1':1},res)
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20); print('RESULT','ALL PASSED' if bad==0 else '%d BAD'%bad); sys.exit(bad>0)

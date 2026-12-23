"""Test 5a: curves of odd blocks (Section 10).  Part 1: random histories, no branching, windings, signed subsets (10.9), (10.10).
Part 2: the weight bound of Lemma 10.2 and its version at fixed electron number (10.11) by exact traces on four blocks.
Control: blocks whose lowest level is odd violate the bounds.  RESULT ok only if there is no violation and the control fails."""
import numpy as np, resource, sys, math, functools
print=functools.partial(print,flush=True)
from fractions import Fraction as Fr
rng=np.random.default_rng(20261223)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>580: print("STOP memory",m); sys.exit(1)
    return m
# ---------- part 1: histories -> curves
def history(edges,V,r,oddN):
    tries=0
    while True:
        tries+=1
        if tries>400: r+=1; tries=0       # e.g. odd r is impossible on an even ring
        p0=rng.integers(0,2,V)
        if (p0.sum()%2)!=oddN: continue
        es=list(rng.integers(0,len(edges),r)); d=np.zeros(V,int)
        for e in es: d[edges[e][0]]^=1; d[edges[e][1]]^=1
        if d.any(): continue
        return p0,es,np.sort(rng.random(r))
def curves(p0,es,ts,edges,V):
    r=len(es); par=[p0.copy()]
    for e in es:
        q=par[-1].copy(); q[edges[e][0]]^=1; q[edges[e][1]]^=1; par.append(q)
    seg=[]                              # odd segments (block,startHop,endHop)
    for B in range(V):
        hs=[j for j in range(r) if B in edges[es[j]][:2]]
        if not hs:
            if p0[B]: seg.append((B,None,None))
            continue
        for a,h in enumerate(hs):
            nx=hs[(a+1)%len(hs)]
            if par[h+1][B]: seg.append((B,h,nx))
    ends={}
    for i,(B,a,b) in enumerate(seg):
        if a is None: continue
        ends.setdefault((a),[]).append((i,0)); ends.setdefault((b),[]).append((i,1))
    assert all(len(ends.get(j,[]))==2 for j in range(r)), "branching"
    seen=set(); out=[]
    for i,s in enumerate(seg):
        if i in seen: continue
        if s[1] is None: seen.add(i); out.append(([i],[],1)); continue
        ids=[];hops=[];w=0.; cur=(i,0)          # enter at start, run up
        while True:
            k,side=cur; seen.add(k); ids.append(k); B,a,b=seg[k]
            l=(ts[b]-ts[a])%1.0
            if a==b: l=1.0
            w+= l if side==0 else -l
            h=b if side==0 else a; hops.append(h)
            two=ends[h]; other=two[0] if two[1]==(k,1-side) else two[1]
            cur=other
            if cur==(i,0): break
        out.append((ids,hops,int(round(w)))); assert abs(w-round(w))<1e-9
    assert sorted(h for c in out for h in c[1])==list(range(r)), "each hop on exactly one curve"
    return seg,out,par
def torus(Lx,Ly):
    E=[]
    for x in range(Lx):
        for y in range(Ly):
            E.append((x+Lx*y,(x+1)%Lx+Lx*y,int(x==Lx-1)))
            if Ly>1: E.append((x+Lx*y,x+Lx*((y+1)%Ly),0))
    return E,Lx*Ly
nh=0; nwind=0; nt=0
for (Lx,Ly) in [(3,1),(4,1),(3,3)]:
    E,V=torus(Lx,Ly)
    for it in range(1500):
        o=int(rng.integers(0,2)); r=int(rng.integers(1,15))
        try: p0,es,ts=history(E,V,r,o) if r>1 else history(E,V,2,o)
        except AssertionError: raise
        seg,cs,par=curves(p0,es,ts,E,V); nh+=1
        tot=0
        for ids,hops,w in cs:
            sp=sum(E[es[h]][2] for h in hops)
            tot+=w
            if sp%2: nwind+=1; assert len(hops)>=Lx, "short winding curve"
        nt+=sum(1 for c in cs if c[2]%2)
        assert (tot-o)%2==0, "parity of N = sum of time windings"
        assert all((p.sum()-tot)%2==0 for p in par)
print(f"1 curves: {nh} random histories, {nwind} space-odd curves, {nt} time-odd curves, no branching, each hop on one curve, all windings consistent")
# coefficients A=cosh(y-x)/cosh(x+y) : (-1)^nb = sum alpha_ij C(nb,i)C(nc,j), nb+nc even ; tanh for odd N
K=12
al={}
for tot in range(0,K+1,2):
    for nb in range(tot+1):
        nc=tot-nb
        s=sum(al[i,j]*math.comb(nb,i)*math.comb(nc,j) for i in range(nb+1) for j in range(nc+1) if (i+j)%2==0 and (i,j)!=(nb,nc))
        al[nb,nc]=(-1)**nb-s
def ser_mul(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a))]
cosh=[Fr(1,math.factorial(n)) if n%2==0 else Fr(0) for n in range(K+1)]
cos=[c*(-1)**(n//2) for n,c in enumerate(cosh)]
sec=[Fr(1)]
for n in range(1,K+1): sec.append(-sum(cos[k]*sec[n-k] for k in range(1,n+1)))
maj=ser_mul(cosh,sec)
ok=all(Fr(abs(al[i,n-i]),math.factorial(i)*math.factorial(n-i))<=maj[n]*math.comb(n,i) for n in range(0,K+1,2) for i in range(n+1))
ta=[0]*(K+1)
for m in range(1,K+1,2): ta[m]=1-sum(ta[k]*math.comb(m,k) for k in range(1,m,2))
print("1 signed subsets: alpha_00..",[al[i,j] for (i,j) in [(0,0),(1,1),(2,0),(0,2),(2,2),(1,3)]]," odd-N coefficients",ta[1:8:2]," coefficientwise majorant cosh(x+y)/cos(x+y) ok:",ok)
# ---------- part 2: weights
def jw(M):
    Z=np.diag([1.,-1.]); a=np.array([[0,1.],[0,0]]); I=np.eye(2); ops=[]
    for i in range(M):
        m=np.eye(1)
        for j in range(M): m=np.kron(m, Z if j<i else a if j==i else I)
        ops.append(m)
    return ops
def herm(n): 
    x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); return (x+x.conj().T)/2
V=4; c=jw(2*V); dim=4**V
n_=[ci.T@ci for ci in c]; NB=[n_[2*B]+n_[2*B+1] for B in range(V)]; Ntot=np.round(np.diag(sum(NB))).astype(int)
Podd=[np.diag((np.round(np.diag(N))%2).astype(float)) for N in NB]
def expm(H,t):
    w,U=np.linalg.eigh(H); return (U*np.exp(-t*w))@U.conj().T
edges=[(i,j,0) for i in range(V) for j in range(i+1,V)]
def blockk(B,conserve,flip,D):
    u,d=c[2*B],c[2*B+1]; I=np.eye(dim)
    nu,nd=n_[2*B],n_[2*B+1]
    p0=(I-nu)@(I-nd); p2=nu@nd; po=Podd[B]
    pair=u.T@d.T
    h=herm(2); 
    if conserve: h[0,1]=h[1,0]=0
    e=np.linalg.eigvalsh(h); h=h-np.eye(2)*e[0]
    ev=h[0,0].real*p0+h[1,1].real*p2+h[0,1]*pair.T@(np.eye(dim))+h[1,0]*pair
    if conserve:                       # condition: odd level >= mean(e0,e2)+D
        base=(h[0,0].real+h[1,1].real)/2
    else: base=0.
    g=herm(2); ge=np.linalg.eigvalsh(g); g=g-np.eye(2)*ge[0]+np.eye(2)*(base+D)
    od=g[0,0].real*nu@(I-nd)+g[1,1].real*nd@(I-nu)+g[0,1]*u.T@d+g[1,0]*d.T@u
    if flip: return ev-0*od+ (od- (2*D)*po if base==0 else od-(2*D)*po)
    return ev+od
def trial(conserve,flip):
    beta=float(rng.uniform(1,12)); D=float(rng.uniform(.5,2))
    k=[blockk(B,conserve,flip,D) for B in range(V)]
    T=[]; nT=[]
    for (i,j,_) in edges:
        t=np.zeros((dim,dim),complex); s=0
        for a in range(2):
            z=(rng.normal()+1j*rng.normal())*.15; m=z*c[2*i+a].T@c[2*j+a]; t+=m+m.conj().T; s+=abs(z)
        T.append(t); nT.append(s)
    H=sum(k)-sum(T); Zfull=np.exp(-beta*np.linalg.eigvalsh(H)).sum()
    o=int(rng.integers(0,2)); r=int(rng.integers(2,7))
    p0,es,ts=history(edges,V,r,o); r=len(es); ts=ts*beta
    seg,cs,par=curves(p0,es,ts/beta,edges,V)
    sel=[x for x in cs if rng.random()<.7] or [cs[0]] if cs else []
    if not sel: return None
    hops=sorted(h for x in sel for h in x[1]); segs=[seg[i] for x in sel for i in x[0]]
    cut=[0.]+[ts[h] for h in hops]+[beta]
    def odd_at(t):
        S=[]
        for (B,a,b) in segs:
            if a is None: S.append(B); continue
            ta_,tb=ts[a],ts[b]
            if (ta_<tb and ta_<t<tb) or (ta_>=tb and (t>ta_ or t<tb)): S.append(B)
        return S
    M=np.eye(dim,dtype=complex); ell=0.; sj=None
    for j in range(len(cut)-1):
        d=cut[j+1]-cut[j]; S=odd_at((cut[j]+cut[j+1])/2); ell+=d*len(S); sj=len(S)
        rest=sum([k[B] for B in range(V) if B not in S],np.zeros((dim,dim)))-sum([T[e] for e,(a,b,_) in enumerate(edges) if a not in S and b not in S],np.zeros((dim,dim)))
        A=expm(rest+sum([k[B] for B in S],np.zeros((dim,dim))),d)
        for B in S: A=Podd[B]@A
        M=A@M
        if j<len(hops): M=T[es[hops[j]]]@M
    logF=sum(math.log(nT[es[h]]) for h in hops)-D*ell+ell/beta*math.log(2)   # 2 = number of odd states of one block
    X=rng.integers(0,2)
    par_=np.where(Ntot%2==0,1,-1)
    full=abs(np.trace(M) if X else np.trace(par_[:,None]*M))/Zfull/math.exp(logF)
    rat=[]
    if conserve:
        wN={}
        for N in range(-1,2*V+2):
            ix=np.where(Ntot==N)[0]
            wN[N]=np.exp(-beta*np.linalg.eigvalsh(H[np.ix_(ix,ix)])).sum() if len(ix) else 0.
        for N in range(0,2*V+1):
            ix=np.where(Ntot==N)[0]; x=abs(np.trace(M[np.ix_(ix,ix)]))
            ref=wN[N] if sj%2==0 else math.sqrt(wN[N-1]*wN[N+1])
            if x>1e-13*Zfull and ref>0: rat.append(x/ref/math.exp(logF))
    return full,rat
allok=ok
for (cons,flip,name,n) in [(False,False,"full Fock, k even with pair mixing",250),(True,False,"number conserving",250),(True,True,"CONTROL lowest level odd",80)]:
    a=[];b=[];i=0
    while i<n:
        q=trial(cons,flip)
        if q is None: continue
        i+=1; a.append(q[0]); b+=q[1]
    bad=sum(x>1+1e-9 for x in a+b); allok&=(bad>0) if flip else (bad==0)
    print(f"2 {name}: {n} curve sets, full-Fock ratio max {max(a):.3f} violations {sum(x>1+1e-9 for x in a)}; fixed N: {len(b)} values max {max(b) if b else 0:.3f} violations {sum(x>1+1e-9 for x in b)}")
mem(); print("RESULT ok" if allok else "RESULT FAILED"); sys.exit(0 if allok else 1)

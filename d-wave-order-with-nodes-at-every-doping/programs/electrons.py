# electrons.py  FLOATING POINT. True electrons (operators with the canonical anticommutation relations, one bit per orbital and spin) on one, two and four vertices.
# Written from the statement of the model only. A: vertex states. B: one bond, every vertex with two site orbitals and all four ends (40 modes). C: a square of four vertices (64 modes),
# signs of all terms, quarter turn about the centre. D: levels of the square in a magnetic field against holes + spinons. Controls that must fail are marked CONTROL.
import numpy as np, itertools, math, resource, sys
rng=np.random.default_rng(11); ONE=np.uint64(1); FAIL=[]
def check(name,val,tol=1e-10):
    ok=val<tol; print(f'{"ok  " if ok else "BAD "} {name}: {val:.1e}'); FAIL.extend([] if ok else [name])
def control(name,val,least=.1):
    ok=val>least; print(f'{"ok  " if ok else "BAD "} CONTROL {name}: {val:.2f} (must be large)'); FAIL.extend([] if ok else [name])
# ---- vectors: (masks, amplitudes); operators c, c*
def merge(m,a):
    if len(m)==0: return m,a
    u,i=np.unique(m,return_inverse=True); b=np.bincount(i.ravel(),weights=a,minlength=len(u)); k=abs(b)>1e-13; return u[k],b[k]
def op(vec,i,create):
    m,a=vec; b=ONE<<np.uint64(i); has=(m&b)!=0; k=~has if create else has; m,a=m[k],a[k]
    return m^b, a*(1-2.*(np.bitwise_count(m&(b-ONE))&1))
def ket(poly,vec):                                                 # poly = list of (coefficient, [modes]) for c*_i1 c*_i2 ... c*_ik
    M,A=[],[]
    for c,mo in poly:
        v=vec
        for i in reversed(mo): v=op(v,i,True)
        M.append(v[0]);A.append(c*v[1])
    return merge(np.concatenate(M),np.concatenate(A))
def bra(poly,vec,cell):
    M,A=[],[]
    for c,mo in poly:
        v=vec
        for i in mo: v=op(v,i,False)
        k=(v[0]&cell)==0; M.append(v[0][k]);A.append(c*v[1][k])
    return merge(np.concatenate(M),np.concatenate(A))
def add(vs):
    vs=[x for x in vs if len(x[1][0])]
    return merge(np.concatenate([x[1][0] for x in vs]),np.concatenate([x[0]*x[1][1] for x in vs])) if vs else (np.zeros(0,np.uint64),np.zeros(0))
nrm=lambda v: float(np.sqrt((v[1]**2).sum()))
VAC=(np.zeros(1,np.uint64),np.ones(1))
def dot(x,y): _,i,j=np.intersect1d(x[0],y[0],return_indices=True); return float(x[1][i]@y[1][j])
# ---- one vertex: orbitals 0..m-1 site, m..m+3 ends (angles 0,90,180,270), m+4..m+7 core (angles 45,135,225,315); mode = 2*orbital+spin
m=2; NO=m+8
mul=lambda p,q:[(a*b,x+y) for a,x in p for b,y in q]; sc=lambda c,p:[(c*a,x) for a,x in p]
cs=lambda o,s:[(1.,[2*o+s])]
sing=lambda i,j:[(2**-.5,[2*i,2*j+1]),(-2**-.5,[2*i+1,2*j])]
def unit(p): return sc(1/nrm(ket(p,VAC)),p)
k0=m+4; D1=mul(sing(k0,k0+1),sing(k0+2,k0+3)); D2=mul(sing(k0+1,k0+2),sing(k0+3,k0)); CORE=[unit(D1+D2),unit(D1+sc(-1,D2))]
def Y(A,s):                                                        # A = sorted tuple of orbitals < m+4; s = spin for odd |A|
    site=[o for o in A if o<m]; B=[o-m for o in A if o>=m]; e=lambda i:m+i
    par=len(B)%2
    if len(B)==0: p=[(1.,[])]
    elif len(B)==2: p=sing(e(B[0]),e(B[1]))
    elif len(B)==4: p=unit(mul(sing(e(0),e(1)),sing(e(2),e(3)))+mul(sing(e(1),e(2)),sing(e(3),e(0))))
    elif len(B)==1: p={t:cs(e(B[0]),t) for t in (0,1)}
    else: o=(({0,1,2,3}-set(B)).pop()+2)%4; r=[b for b in B if b!=o]; p={t:mul(cs(e(o),t),sing(e(r[0]),e(r[1]))) for t in (0,1)}
    for a in reversed(site):
        p=sc(2**-.5,mul(cs(a,0),p[1])+sc(-1,mul(cs(a,1),p[0]))) if par else {t:mul(cs(a,t),p) for t in (0,1)}; par^=1
    return p[s] if par else p
N=[0,1,1,2]; mem={}                                                # n: 0 empty, 1 up, 2 down, 3 = f*_up f*_dn|0>
def state(A,n,core=True):
    if (A,n,core) not in mem: mem[A,n,core]=mul(Y(A,n-1 if n in (1,2) else 0),CORE[((len(A)-N[n])//2)%2] if core else [(1.,[])])
    return mem[A,n,core]
FM=np.zeros((2,4,4)); FM[0][0,1]=FM[1][0,2]=FM[0][2,3]=1; FM[1][1,3]=-1     # FM[s][n',n]=<n'|f_s|n>
shift=lambda p,v,g=None:[(c,[2*NO*v+(x if g is None else 2*g[x//2]+x%2) for x in mo]) for c,mo in p]
sets=[A for r in range(m+5) for A in itertools.combinations(range(m+4),r)]; ns=lambda A:(1,2) if len(A)%2 else (0,3)
# ---- A
allst=[(A,n) for A in sets for n in ns(A)]; vec={x:ket(state(*x),VAC) for x in allst}
by={};[by.setdefault(sum(1<<o for o in x[0]),[]).append(x) for x in allst]
check('A  the 128 vertex states are orthonormal',max(abs(dot(vec[x],vec[y])-(x==y)) for g in by.values() for x in g for y in g))
v2={x:ket(state(*x,False),VAC) for x in allst}
control('no core electrons: the two states of an even set are the same state, overlap',max(abs(dot(v2[x],v2[y])) for g in by.values() for x in g for y in g if x!=y))
turn=list(range(m))+[m+(i+1)%4 for i in range(4)]+[k0+(i+1)%4 for i in range(4)]; mir=list(range(m))+[m+i for i in (2,1,0,3)]+[k0+i for i in (1,0,3,2)]
def sym(g,chi): return max(nrm(add([(1,ket(shift(state(A,n),0,g),VAC)),(-chi**((len(A)-N[n])//2),vec[tuple(sorted(g[o] for o in A)),n])])) for A,n in allst)
check('A  quarter turn of |A,n> = (-1)^((|A|-N)/2) |turned A,n>',sym(turn,-1)); check('A  mirror x -> -x: factor 1',sym(mir,1)); control('quarter turn without this sign',sym(turn,1))
def lower(v): return add([(1,op(op(v,2*o,False),2*o+1,True)) for o in range(NO)])
check('A  spin: S^- |A,up> = |A,dn>, S^- |A,0> = S^- |A,2> = 0',max(nrm(add([(1,lower(vec[A,n]))]+([(-1,vec[A,2])] if n==1 else []))) if n!=2 else 0 for A,n in allst))
al=1-2**-.5; e1=e2=0.
for A,n in allst:
    if 0 not in A: continue
    for s in (0,1):
        r=op(vec[A,n],s,False); A2=A[1:]; rule=[(-FM[s][q,n]*(1-al*(n==3)),vec[A2,q]) for q in ns(A2)]
        r=add([(1,r)]+rule); e1=max([e1]+[abs(dot(r,vec[A2,q])) for q in ns(A2)]); e2=max(e2,nrm(r) if n!=0 else 0)
check('A  bare electron c_(a1,s) = (hole at a1) f_s (1 - alpha n_(-s)) on the states kept',e1); check('A  the rest of c_(a1,s)|A,n> is zero unless n = 0',e2)
# ---- many vertices. label = (tuple of sets, tuple of n)
def product(lab,g=None,to=None):
    v=VAC
    for i in reversed(range(len(lab[0]))): v=ket(shift(state(lab[0][i],lab[1][i]),i if to is None else to[i],g),v)
    return v
cell=lambda v:np.uint64(((1<<2*NO)-1)<<(2*NO*v))
def E(vec,v,A2,n2,A,n): return ket(shift(state(A2,n2),v),bra(shift(state(A,n),v),vec,cell(v)))
tog=lambda A,*o:tuple(sorted(set(A)^set(o)))
def lad(vec,v,A,e,s,dag):                                           # a_((l,v),s) or its adjoint, on a vector with the set A at v
    F=FM[s].T if dag else FM[s]; return add([(F[q,n],E(vec,v,tog(A,e),q,A,n)) for n in ns(A) for q in ns(tog(A,e)) if F[q,n]])
def even(vec,v,A,*o): return add([(1,E(vec,v,tog(A,*o),n,A,n)) for n in ns(A)])
def frule(ph,v,s,dag,jw=True):                                      # f_(v,s) on {n-tuple: amplitude}
    F=FM[s].T if dag else FM[s]; out={}
    for n,a in ph.items():
        for q in range(4):
            if F[q,n[v]]: k=n[:v]+(q,)+n[v+1:]; out[k]=out.get(k,0)+a*F[q,n[v]]*((-1)**sum(N[x] for x in n[:v]) if jw else 1)
    return out
HOP=[(1,0,True,0,False),(1,1,True,1,False)]; PAIR=[(1,0,True,1,True),(-1,1,True,0,True)]
def terms(eta,hc): L=HOP+[(eta*c,s,d,r,e) for c,s,d,r,e in PAIR]; return [(c,x) for c,s,d,r,e in L for x in (([('v',s,d),('w',r,e)]) if not hc else [('w',r,not e),('v',s,not d)],)]
def true_S(vec,A,bond,eta,hc):
    (v,ev),(w,ew)=bond; out=[]
    for c,ops in terms(eta,hc):
        x=vec; B=list(A)
        for who,s,d in reversed(ops): u,e=(v,ev) if who=='v' else (w,ew); x=lad(x,u,B[u],e,s,d); B[u]=tog(B[u],e)
        out.append((c,x))
    return add(out)
def rule_S(lab,bond,eta,hc,jw=True):
    (v,ev),(w,ew)=bond; A=list(lab[0]); A[v]=tog(A[v],ev); A[w]=tog(A[w],ew); out={}
    for c,ops in terms(eta,hc):
        ph={lab[1]:c}
        for who,s,d in reversed(ops): ph=frule(ph,v if who=='v' else w,s,d,jw)
        for k,a in ph.items(): out[tuple(A),k]=out.get((tuple(A),k),0)+a
    return out
def true_T(vec,A,bond,i,j): (v,ev),(w,ew)=bond; return even(even(vec,w,A[w],j,ew),v,A[v],i,ev)     # electron from a_j of w to a_i of v, electron on the bond turns
def rule_T(lab,bond,i,j): (v,ev),(w,ew)=bond; A=list(lab[0]); A[v]=tog(A[v],i,ev); A[w]=tog(A[w],j,ew); return {(tuple(A),lab[1]):1.}
pred=lambda d,**k:[(-a,product(l,**k)) for l,a in d.items() if a]
diff=lambda x,d,**k:nrm(add([(1,x)]+pred(d,**k)))
# ---- B: one bond, 2 vertices with all ends
E0,N0,W0,S0=m,m+1,m+2,m+3; bond=((0,E0),(1,W0)); eS=eT=eD=eR=0.; cB=0.; nS=nT=nD=0
for r in range(70):
    A=sets[rng.integers(64)];B=sets[rng.integers(64)]
    if (E0 in A)==(W0 in B): B=tog(B,W0)
    if r%2: A=tuple(sorted(set(A)|{0}));B=tuple(sorted(set(B)|{0}))
    lab=((A,B),(ns(A)[rng.integers(2)],ns(B)[rng.integers(2)])); x=product(lab)
    for eta in (1,-1):
        for hc in (False,True): y=true_S(x,lab[0],bond,eta,hc); eS=max(eS,diff(y,rule_S(lab,bond,eta,hc))); cB=max(cB,diff(y,rule_S(lab,bond,eta,hc,False))); nS+=nrm(y)>0
    for i in range(m):
        for j in range(m):
            if i not in A and j in B: eT=max(eT,diff(true_T(x,lab[0],bond,i,j),rule_T(lab,bond,i,j))); nT+=1
    if 0 in A and 0 in B:                                           # bare pair Delta_l = c_(w,dn) c_(v,up) - c_(w,up) c_(v,dn)
        M=2*NO; y=add([(1,op(op(x,0,False),M+1,False)),(-1,op(op(x,1,False),M,False))]); A2=(A[1:],B[1:]); out={}
        for c,s,r2 in ((1,0,1),(-1,1,0)):
            for n,a in frule({lab[1]:1-al*(lab[1][0]==3)},0,s,False).items():
                for k,b in frule({n:a*(1-al*(n[1]==3))},1,r2,False).items(): out[A2,k]=out.get((A2,k),0)+c*b
        res=add([(1,y)]+pred(out)); P=res
        for v in (0,1): P=even(P,v,A2[v])
        eD=max(eD,nrm(P)); nD+=1
check(f'B  hop and pair term S_l against w (f*f + eta f*f*), {nS} cases not zero',eS); control('B  f that commute on different vertices',cB); check(f'B  move T_l against hole hopping with coefficient 1, {nT} cases',eT)
check(f'B  bare singlet pair of a1 orbitals against b*b* f~f~ on the states kept, {nD} cases',eD)
# ---- C: square. vertices 0=(0,0),1=(1,0),2=(1,1),3=(0,1); bonds (v,end),(w,end), eta
NO4=m+2+4                                                           # four vertices keep only their two ends: relabel orbitals to 16 modes per vertex
ends=[(E0,N0),(W0,N0),(W0,S0),(E0,S0)]
def shift(p,v,g=None):
    def f(x):
        o=x//2 if g is None else g[x//2]; o=o if o<m else (m+ends[v].index(o) if o<m+4 else o-2); return 2*NO4*v+2*o+x%2
    return [(c,[f(x) for x in mo]) for c,mo in p]
cell=lambda v:np.uint64(((1<<2*NO4)-1)<<(2*NO4*v))
BO=[((0,E0),(1,W0),1),((1,N0),(2,S0),-1),((3,E0),(2,W0),1),((0,N0),(3,S0),-1)]; face=[(E0,N0),(W0,N0),(W0,S0),(E0,S0)]
def rand_lab():
    A=[set(a for a in range(m) if rng.random()<.5) for _ in range(4)]
    for (v,ev),(w,ew),_ in BO: (A[v].add(ev) if rng.random()<.5 else A[w].add(ew))
    A=tuple(tuple(sorted(a)) for a in A); return A,tuple(ns(a)[rng.integers(2)] for a in A)
eS=eT=eB=eQ=cQ=cS=0.; to=[1,2,3,0]; rotb=[1,2,3,0]                    # quarter turn about the centre: vertex v -> to[v]; bond 0 -> 1 -> 2 -> 3 -> 0
for r in range(14):
    lab=rand_lab(); x=product(lab); rx=product(lab,g=turn,to=to); rA=[None]*4
    for v in range(4): rA[to[v]]=tuple(sorted(turn[o] for o in lab[0][v]))
    for b,(a,c,eta) in enumerate(BO):
        im=lambda z:(to[z[0]],turn[z[1]]); a2,c2,eta2=im(a),im(c),BO[rotb[b]][2]; hc=bool(rng.integers(2)); d=rule_S(lab,(a,c),eta,hc); y=true_S(x,lab[0],(a,c),eta,hc)
        eS=max(eS,diff(y,d)); cS=max(cS,diff(y,rule_S(lab,(a,c),eta,hc,False))); eQ=max(eQ,diff(true_S(rx,rA,(a2,c2),eta2,hc),d,g=turn,to=to))
        cQ=max(cQ,diff(true_S(rx,rA,(a2,c2),1,hc),rule_S(lab,(a,c),1,hc),g=turn,to=to))     # eta = +1 on all bonds
        for i in range(m):
            for j in range(m):
                for (p,q) in ((a,c),(c,a)):
                    if i not in lab[0][p[0]] and j in lab[0][q[0]]:
                        eT=max(eT,diff(true_T(x,lab[0],(p,q),i,j),rule_T(lab,(p,q),i,j)))
                        if rng.random()<.3:
                            eQ=max(eQ,diff(true_T(rx,rA,(im(p),im(q)),i,j),rule_T(lab,(p,q),i,j),g=turn,to=to))
    y=x
    for v in range(4): y=even(y,v,lab[0][v],*face[v])
    eB=max(eB,diff(y,{(tuple(tog(lab[0][v],*face[v]) for v in range(4)),lab[1]):1.}))
check('C  square, 64 modes: hop and pair terms against f with all signs',eS); control('C  commuting f',cS); check('C  moves T_l, both directions',eT); check('C  face term B_p',eB)
check('C  quarter turn about the centre, eta = + on x bonds and - on y bonds: H keeps its form',eQ); control('C  eta = +1 on all bonds is not invariant',cQ)
# ---- D: levels of the square, rule matrix in the basis |sigma,S,Phi> against sums; field: phases A_l for site electrons, theta_l for the electron on the bond
def levels(Nh,sz,t,w,K,Al,th,eta=(1,-1,1,-1)):
    basis=[]
    for emp in itertools.combinations(range(4*m),Nh):
        for sg in itertools.product((0,1),repeat=4):
            A=[set(a for a in range(m) if v*m+a not in emp) for v in range(4)]
            for s,(a,c,_) in zip(sg,BO): (A[a[0]].add(a[1]) if s==0 else A[c[0]].add(c[1]))
            for n in itertools.product(range(4),repeat=4):
                if all(len(A[v])%2==N[n[v]]%2 for v in range(4)) and sum((0,1,-1,0)[x] for x in n)==sz: basis.append((tuple(tuple(sorted(x)) for x in A),n))
    ix={b:i for i,b in enumerate(basis)}; H=np.zeros((len(basis),)*2,complex)
    for b,i in ix.items():
        for l,(a,c,_) in enumerate(BO):
            s=a[1] in b[0][a[0]]; ph=np.exp(1j*th[l]*(1 if s else -1))     # the electron on the bond goes from a to c, or back
            for k,x in rule_S(b,(a,c),eta[l],False).items(): H[ix[k],i]+=w*x*ph
            for k,x in rule_S(b,(a,c),eta[l],True).items(): H[ix[k],i]+=w*x*ph
            for (p,q,sg) in ((a,c,-1),(c,a,1)):                              # site electron from q to p
                for ii in range(m):
                    for j in range(m):
                        if ii not in b[0][p[0]] and j in b[0][q[0]]:
                            for k in rule_T(b,(p,q),ii,j): H[ix[k],i]-=t*ph*np.exp(1j*sg*Al[l])
        H[i,i]+=K/2; A2=tuple(tog(b[0][v],*face[v]) for v in range(4)); pb=np.prod([np.exp(1j*th[l]*(1 if a[1] in b[0][a[0]] else -1)) for l,(a,c,_) in enumerate(BO)]); H[ix[A2,b[1]],i]-=K/2*pb
    assert abs(H-H.conj().T).max()<1e-12
    ev=np.linalg.eigvalsh(H); out=[]; Nf=sum(N[x] for x in basis[0][1])%2
    for u3 in (1,-1):                                                       # two classes of Z2 fields
        u=(1,1,1,u3); S=[tuple(x) for x in itertools.combinations(range(4*m),Nh)]; iS={x:i for i,x in enumerate(S)}; Hb=np.zeros((len(S),)*2,complex)
        for x,i in iS.items():
            for l,(a,c,_) in enumerate(BO):
                for p,q,sg in ((a[0],c[0],-1),(c[0],a[0],1)):               # electron q -> p means hole p -> q
                    for ii in range(m):
                        for j in range(m):
                            if p*m+ii in x and q*m+j not in x: Hb[iS[tuple(sorted(set(x)-{p*m+ii}|{q*m+j}))],i]-=t*u[l]*np.exp(1j*sg*Al[l])
        Ph=[n for n in itertools.product(range(4),repeat=4) if sum(N[x] for x in n)%2==Nf and sum((0,1,-1,0)[x] for x in n)==sz]; iP={x:i for i,x in enumerate(Ph)}; Hf=np.zeros((len(Ph),)*2)
        for x,i in iP.items():
            for l,(a,c,_) in enumerate(BO):
                for hc in (False,True):
                    for co,ops in terms(eta[l],hc):
                        ph={x:co}
                        for who,s,d in reversed(ops): ph=frule(ph,a[0] if who=='v' else c[0],s,d)
                        for k,y in ph.items(): Hf[iP[k],i]+=w*u[l]*y
        out.append((np.linalg.eigvalsh(Hb)[:,None]+np.linalg.eigvalsh(Hf)[None,:]+(K if u3<0 else 0)).ravel())
    out=np.sort(np.concatenate(out)); assert len(out)==len(ev); return len(ev),abs(ev-out).max()
Al=rng.uniform(-2,2,4); th=rng.uniform(-3,3,4)
for Nh,sz in ((1,1),):
    n,e=levels(Nh,sz,.7,1.3,.45,Al,th); check(f'D  {n} levels of the square with {Nh} hole(s), flux {Al[0]+Al[1]-Al[2]-Al[3]:.2f}, random line integrals on the bonds: H against holes + spinons',e)
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('electrons.py:', 'FAILED '+str(FAIL) if FAIL else 'all checks passed'); sys.exit(bool(FAIL))

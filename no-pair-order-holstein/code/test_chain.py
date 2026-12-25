# Test of the amplitude bound of Section 11 (whole chain: best repair, components, forest formula, partial coupling), time dependent fields.
# NOT a proof. 3 x 3 torus, kappa = 1, U = 1.75, 2600 bits. K_A from the resummation identity by inversion, compared with the bound of the lemma,
# in which the static exponent is the actual energy difference per component and err(l) = 0 (stricter than the lemma). 180 random cases, about 100 seconds.
import numpy as np, itertools, math, time, resource
from flint import arb,arb_mat,ctx
ctx.prec=2600; rng=np.random.default_rng(4242); t0=time.time(); L=3; N=9; t=np.zeros((N,N)); U=1.75; g=1.002; nt=6
for x in range(L):
    for y in range(L):
        for a,b in ((1,0),(0,1)):
            i,j=x*L+y,((x+a)%L)*L+(y+b)%L; t[i,j]+=.25; t[j,i]+=.25
def dist(i,j): a=abs(i//L-j//L); b=abs(i%L-j%L); return min(a,L-a)+min(b,L-b)
lev=np.array([1.002,1.2,1.5,1.75,2.2,2.9]); lev=np.r_[lev,-lev]
def ex(h,dt): return (arb_mat([[arb(float(h[i,j]))*arb(-dt) for j in range(N)] for i in range(N)])).exp()
I=arb_mat([[arb(int(i==j)) for j in range(N)] for i in range(N)])
def zeta(path,dt,x=None,y=None):   # path (nt,N); returns zeta, zeta*rho(x,y)
    B=I; cache={}
    for k in range(nt):
        key=path[k].tobytes()
        if key not in cache: cache[key]=ex(np.diag(path[k])-t,dt)
        B=cache[key]*B
    D=(I+B); z=D.det()*(arb(float(path.sum()))*arb(dt)/2).exp()
    if x is None: return z,None
    G=D.solve(B); return z,z*G[y,x]
def trees(n):
    if n==2: yield [(0,1)]; return
    for p in itertools.product(range(n),repeat=n-2):
        deg=[1+p.count(i) for i in range(n)]; e=[]
        for v in p:
            u=min(i for i in range(n) if deg[i]==1); e.append((u,v)); deg[u]-=1; deg[v]-=1
        a,b=[i for i in range(n) if deg[i]==1]; e.append((a,b)); yield e
def tra(s): return np.abs(np.linalg.eigvalsh(np.diag(s)-t)).sum()
worst=-1e9; need=-1e9; cnt=0; big=0; lem1=9; hist=[]; ctl=[]
for trial in range(180):
    beta=float(rng.choice([4,20,60,200])); dt=beta/nt; l=int(rng.integers(0,2)); mu=rng.uniform(-.3,.3)
    s=rng.choice([-1,1],N)*rng.uniform(g,1.3*U,N); nb=int(rng.integers(1,4)); bad=rng.choice(N,nb,replace=False); s[bad]=rng.uniform(-1,1,nb)
    if trial%3==0: s[bad]=np.sign(s[bad])*rng.uniform(.85,1,nb)
    # best repair over coarse levels, allowed at the bad sites (E+delta*#, delta=.002)
    com=np.array(list(itertools.product(lev,repeat=nb))); S=np.repeat(s[None],len(com),0); S[:,bad]=com
    M=-np.repeat(t[None],len(com),0); M[:,range(N),range(N)]+=S; w=np.linalg.eigvalsh(M); e=((S+mu)**2).sum(1)/(2*U)-np.abs(w).sum(1); rho=S[e.argmin()]
    B=[b for b in range(N) if rho[b]!=s[b]]; En=lambda f:((f+mu)**2).sum()/(2*U)-tra(f)
    for r in range(1,nb+1):
        for A in itertools.combinations(B,r): f=rho.copy(); f[list(A)]=s[list(A)]; lem1=min(lem1,(En(f)-En(rho))/r)
    Dg=np.abs(np.linalg.eigvalsh(np.diag(rho)-t)).min(); eps=Dg*float(rng.choice([1/8,1e-3,1e-6,1e-8])); m0=math.log(1+Dg/8)
    v=rng.uniform(-1,1,(nt,N)); v-=v.mean(0); v*=eps*rng.random(N)/np.abs(v).max(0)
    V=[]
    for b in rng.choice(N,int(rng.integers(0,2)),replace=False):
        q=rng.normal(size=nt)*rng.choice([.1,.4,1.]); q-=q.mean(); v[:,b]=q
        if np.abs(q).max()>eps: V.append(int(b))
    x,y=[int(q) for q in rng.choice(N,2,replace=False)]; Q=sorted(set([x,y]+B+V))
    if len(Q)>5: continue
    a=s+v; a0=a.copy(); a0[:,B]=rho[B]
    for b in V:
        if b not in B: a0[:,b]=s[b]
    comp=[]; left=set(Q)
    while left:
        c={left.pop()}; go=True
        while go: go={q for q in left if any(dist(q,p)<=l for p in c)}; c|=go; left-=go
        comp.append(sorted(c))
    core=[c for c in comp if x in c or y in c]; oth=[c for c in comp if c not in core]
    def field(on): f=a0.copy(); f[:,on]=a[:,on]; return f
    z0,_=zeta(a0,dt); cs=sum(core,[]); K={}; F={}; W={}
    for r in range(len(oth)+1):
        for T in itertools.combinations(range(len(oth)),r):
            o=sum([oth[i] for i in T],[]); z,zr=zeta(field(cs+o),dt,x,y); F[T]=(zr/z0)**2; W[T]=(zeta(field(o),dt)[0]/z0)**2
    for r in range(len(oth)+1):
        for T in itertools.combinations(range(len(oth)),r):
            K[T]=F[T]-sum((K[T2]*W[tuple(i for i in T if i not in T2)] for r2 in range(r) for T2 in itertools.combinations(T,r2)),arb(0))
    gam=math.sqrt(eps/(2*(Dg-eps))); om=2*gam+gam*gam; Sb=np.abs(a-a0).sum(0)*dt; v1=np.abs(v).sum(0)*dt
    for T,k in K.items():
        A=sorted(cs+sum([oth[i] for i in T],[])); n=len(A)
        if n<2: continue
        tot=0.
        for e in trees(n):
            deg=[0]*n; p=1.
            for i,j in e: deg[i]+=1; deg[j]+=1; d=dist(A[i],A[j]); p*=8*math.exp(-m0*d)+(d<=l)
            for i in range(n):
                for q in range(1,deg[i]+1): p*=Sb[A[i]]+q+1
            tot+=p
        ln=(n+1)*math.log(4)+math.log(tot); AB=[b for b in A if b in B]
        for b in A:
            if b in B or b in V: ln+=math.log(4)+2*om*Sb[b]+v1[b]
        for c in core+[oth[i] for i in T]:
            f=rho.copy(); cb=[b for b in c if b in B]; f[cb]=s[cb]; ln+=beta*(tra(f)-tra(rho))
        kk=abs(k); 
        if not bool(kk>0): continue
        lk=float(kk.log()); cnt+=1; worst=max(worst,(lk-ln)); hist.append((lk-ln)/n)
        if AB and beta>50 and eps<1e-5: ctl.append((lk-ln)/(beta*len(AB)))
        if AB: need=max(need,(lk-ln)/(beta*len(AB)))
        big+=len(T)>0
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>8e8: raise SystemExit('memory')
print("amplitudes %d (with more than the components of x and y: %d), beta 4 to 200, trials %d"%(cnt,big,trial+1))
print("largest ln|K| - ln(bound with err = 0): %.2f (must be <= 0); at the bad sites per site and beta: %.4f"%(worst,need))
print("large beta, small eps: %d cases, a bound with a static exponent lower by 0.1 kappa per site is violated in %d of them (must be > 0)"%(len(ctl),sum(c>-.1 for c in ctl)))
print("lemma on the best repair: smallest energy rise per site put back: %.4f"%lem1)
print("RESULT test_chain:","PASS" if worst<=0 and sum(c>-.1 for c in ctl)>0 and lem1>=.002 and cnt>100 else "FAIL")

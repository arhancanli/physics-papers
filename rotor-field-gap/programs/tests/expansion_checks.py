# Tests of the steps that the other programs do not touch (floating point; they can refute, they prove nothing):
#  1. Lemma 4.2 on rings of spins with a bounded perturbation: the gap promised by (4.2) against exact diagonalisation;
#  2. the tree gauge of Section 5.4: |eta'_b| <= (m^2/6) sup|d eta| on random connected sets of m bonds;
#  3. the resummation in the proof of Lemma 4.1: activities of polymers, computed one by one, give <Omega,G^l Omega>;
#  4. inequality (3.1), which gives Theorem 1.1, on rings of rotors (the derivation is the same in one dimension).
# With the word control: wrong versions of all four; then the output is REFUSED and the exit status 1.
import numpy as np, itertools, sys, resource
from math import exp
CONTROL='control' in sys.argv[1:]; rng=np.random.default_rng(5); bad=0; viol=[]
def rep(n,c,*v):
    global bad; bad+=(not c); print(('ok   ' if c else 'BAD  ')+n,*[f'{x:.6g}' for x in v])
# 1. H = sum (1-|0><0|) + g sum_i B_i, B random symmetric on two neighbours, norm 1.  Items: bonds, support 2, two per site, norm e^{sg}-1.
def promised(g):
    best=0
    for s in np.arange(1,12,.25):
        for a in np.arange(.05,1,.05):
            g0=exp(a)*(1+a/3)**2; w=exp(s*g)-1; Z=0
            for _ in range(200):
                Z=2*w*(g0*(1+Z))**2
                if Z>1: break
            else:
                t=(a/3)/(exp(-s)*g0+Z)
                if t>1: best=max(best,np.log(t)*.999999/s)
    return best
def ring_gap(n,q,g):
    H=np.zeros((q**n,)*2); one=np.eye(q); h=np.diag([0.]+[1.]*(q-1))
    def put(ops): 
        r=np.eye(1)
        for i in range(n): r=np.kron(r,ops.get(i,one))
        return r
    for i in range(n): H+=put({i:h})
    B=rng.standard_normal((q*q,)*2); B=B+B.T; B/=np.abs(np.linalg.eigvalsh(B)).max(); u,sv,vt=np.linalg.svd(B.reshape(q,q,q,q).transpose(0,2,1,3).reshape(q*q,q*q))
    for i in range(n):
        for k in range(q*q): H+=g*sv[k]*put({i:u[:,k].reshape(q,q),(i+1)%n:vt[k].reshape(q,q)})
    e=np.linalg.eigvalsh(H); return e[1]-e[0]
for g in [.0005,.001,.002]:
    p=promised(g); r=min(ring_gap(n,q,g) for n,q in [(4,3),(6,2),(8,2),(6,2),(4,4)])
    if not CONTROL: rep(f'1 perturbation {g}: promised gap, smallest exact gap',0<p<=r,p,r)
if CONTROL:                                        # the same promise if the perturbation were 2000 times larger
    g=.0005; p=promised(g); viol.append(min(ring_gap(n,2,2000*g) for n in (6,8,8,8))<p)
# 2. tree gauge
def tree(N,m,trials):
    idx=lambda c:(c[0]*N+c[1])*N+c[2]; w=0
    eta=rng.standard_normal((3,N,N,N)); 
    for _ in range(trials):
        kind=rng.integers(3)
        if kind==0: eta=rng.standard_normal((3,N,N,N))
        elif kind==1: x=np.indices((N,)*3); M=rng.standard_normal((3,3)); eta=np.einsum('ij,jabc->iabc',M,x.astype(float))
        else: x=np.indices((N,)*3); eta=np.stack([0*x[0],x[0].astype(float),0*x[0]])
        f=0
        for i in range(3):
            for j in range(i+1,3):
                c=eta[i]+np.roll(eta[j],-1,i)-np.roll(eta[i],-1,j)-eta[j]; sl=[slice(None)]*3; sl[i]=slice(0,N-1); sl[j]=slice(0,N-1); f=max(f,np.abs(c[tuple(sl)]).max())
        start=tuple(rng.integers(0,N,3)); sites=[start]; bonds={}
        if rng.random()<.5:                        # a rectangle: the worst sets are close to simple loops
            a,b=rng.integers(1,N,2); p=[(i,0) for i in range(a)]+[(a,j) for j in range(b)]+[(i,b) for i in range(a,0,-1)]+[(0,j) for j in range(b,0,-1)]
            p=[(u,v,0) for u,v in p]; 
            for u,v in zip(p,p[1:]+p[:1]): bonds[(min(u,v),max(u,v))]=1
        else:
            while len(bonds)<m:
                c=sites[rng.integers(len(sites))]; i=rng.integers(3); s=rng.choice([-1,1]); d=list(c); d[i]+=s; d=tuple(d)
                if 0<=d[i]<N: bonds[(min(c,d),max(c,d))]=1; sites.append(d)
        val=lambda u,v: eta[[k for k in range(3) if u[k]!=v[k]][0]][u]      # u<v
        adj={}
        for u,v in bonds: adj.setdefault(u,[]).append(v); adj.setdefault(v,[]).append(u)
        r=next(iter(adj)); phi={r:0.}; st=[r]
        while st:
            u=st.pop()
            for v in adj[u]:
                if v not in phi: phi[v]=phi[u]-(val(u,v) if u<v else -val(v,u)); st.append(v)
        w=max(w,max(abs(val(u,v)+phi[v]-phi[u]) for u,v in bonds)/(f*len(bonds)**2))
    return w
w=tree(7,14,3000)
if CONTROL: viol.append(w>1/17)
else: rep('2 tree gauge: largest |eta_b| / (m^2 sup|d eta|), allowed 1/6; a square loop gives 1/16',w<=1/6,w)
# 3. three sites with three states each, bonds (0,1), (1,2), l steps
def polymer(l,neighbours=True):
    q=3; s=.7; I=np.eye(q); B=[rng.standard_normal((q*q,)*2)*.4 for _ in range(2)]; B=[b+b.T for b in B]
    h=np.diag([0.,1.,1.7]); H0=lambda n: sum(np.kron(np.kron(np.eye(q**i),h),np.eye(q**(n-1-i))) for i in range(n))
    def ex(H): e,v=np.linalg.eigh(H); return (v*np.exp(-s*e))@v.T
    E2=ex(H0(2)); V0,V1=np.kron(B[0],I),np.kron(I,B[1]); one=np.diag([1.,0,0]); Q=ex(h)-one
    c={((0,),'Q'):Q,((1,),'Q'):Q,((2,),'Q'):Q,((0,1),'T'):ex(H0(2)+B[0])-E2,((1,2),'T'):ex(H0(2)+B[1])-E2,((0,1,2),'T'):ex(H0(3)+V0+V1)-ex(H0(3)+V0)-ex(H0(3)+V1)+ex(H0(3))}
    step=[k for r in range(4) for k in itertools.combinations(c,r) if len(set().union(*[set(x[0]) for x in k]))==sum(len(x[0]) for x in k)]
    def act(M,sup,X,sites):                       # operator M on the factors sup acting on the vector X with factors sites
        ax=[sites.index(j) for j in sup]; k=len(sup); Y=np.tensordot(M.reshape((q,)*(2*k)),X,axes=(list(range(k,2*k)),ax)); return np.moveaxis(Y,list(range(k)),ax)
    memo={}
    def activity(pol):
        if pol in memo: return memo[pol]
        sites=sorted(set().union(*[set(C[0]) for C,i in pol])); X=np.zeros((q,)*len(sites)); X[(0,)*len(sites)]=1; O=X.copy()
        for i in range(l):
            here=[C for C,ii in pol if ii==i]; busy=set().union(*[set(C[0]) for C in here]) if here else set()
            for C in here: X=act(c[C],C[0],X,sites)
            for j in sites:
                if j not in busy: X=act(one,(j,),X,sites)
        memo[pol]=float((X*O).sum()); return memo[pol]
    tot=0.
    for conf in itertools.product(step,repeat=l):
        cl=[(C,i) for i in range(l) for C in conf[i]]; comp=[]; left=set(cl)
        while left:
            g=[left.pop()]; st=list(g)
            while st:
                C,i=st.pop()
                for D in [D for D in left if neighbours and abs(D[1]-i)==1 and set(D[0][0])&set(C[0])]: left.remove(D); g.append(D); st.append(D)
            comp.append(tuple(sorted(g)))
        w=1.
        for g in comp: w*=activity(g)
        tot+=w
    X=np.zeros(q**3); X[0]=1; G=ex(H0(3)+V0+V1); return X@np.linalg.matrix_power(G,l)@X,tot
for l in (1,2,3):
    z,t=polymer(l,not CONTROL)
    if CONTROL: viol+=[abs(z-t)>1e-3*abs(z)]*(l>1)
    else: rep(f'3 polymers, {l} steps: <Omega,G^l Omega>, sum over compatible polymers',abs(z-t)<1e-11*abs(z),z,t)
# 4. rings of rotors, neutral sector
def rotor(L,U,J,cut=4):
    st=[c for c in itertools.product(range(-cut,cut+1),repeat=L) if sum(c)==0 and sum(abs(x) for x in c)<=2*cut]; ix={c:i for i,c in enumerate(st)}; n=len(st)
    H=np.zeros((n,n)); C=np.zeros((L,L,n,n)) if n<700 else None
    def hop(x,y):
        K=np.zeros((n,n))
        for c,i in ix.items():
            t=list(c); t[x]+=1; t[y]-=1; j=ix.get(tuple(t))
            if j is not None: K[j,i]=1
        return K
    H+=np.diag([U*sum(x*x for x in c) for c in st])
    for x in range(L): K=hop(x,(x+1)%L); H-=J/2*(K+K.T)
    e,v=np.linalg.eigh(H); g=v[:,0]; G=np.array([1.]+[float(g@(hop(0,y)@g)) for y in range(1,L)])   # <cos(theta_0-theta_y)>
    k=2*np.pi/L; f=np.sqrt(2)*np.cos(k*np.arange(L)); m2=G.sum()/L; gL=sum(f[x]*f[y]*G[(x-y)%L] for x in range(L) for y in range(L))/L**2
    return e[1]-e[0],2*np.sin(np.pi/L),m2,gL
for L,U,J in [(4,.3,1.),(4,1.,1.),(5,.5,1.),(5,2.,1.),(6,1.,1.)]:
    gap,k,m2,gL=rotor(L,U,J,cut=4 if L<6 else 3); b=k*np.sqrt(8*U*J)/(m2-gL)
    if CONTROL: viol+=[gap>k*np.sqrt(8*U*J)/(m2-gL)/6]*(U<2)
    else: rep(f'4 rotor ring L={L} U={U} J={J}: gap, right side of (3.1), spin wave energy',gap<=b,gap,b,k*np.sqrt(2*U*J))
if CONTROL: print('violated:',sum(viol),'of',len(viol)); print('REFUSED' if all(viol) else 'NOT REFUSED'); raise SystemExit(1 if all(viol) else 0)
mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3); print('peak memory MB',round(mb)); bad+=mb>300
print('RESULT expansion_checks','PASS' if bad==0 else f'BAD {bad}'); raise SystemExit(0 if bad==0 else 1)

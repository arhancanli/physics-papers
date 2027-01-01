# check.py : every inequality of the paper on random instances, with an independent operator code (full Fock space of 6 sites, 4096 states).
# Ring of 6 sites, random complex even pair function g(r) = g(-r); B+ = P sum_{x != y} g(x-y) c+_{x up} c+_{y dn} P / sqrt2.
import numpy as np, math, sys, resource
V=6; N=4**V; rng=np.random.default_rng(5); ALL=np.arange(N)
def par(m): 
    p=np.zeros(N,int)
    for b in range(2*V): p^=(m>>b)&1
    return p
def cre(mode):                                        # creation operator as (valid states, targets, signs)
    ok=((ALL>>mode)&1)==0; s=ALL[ok]; return s,s|(1<<mode),1-2*par(ALL&((1<<mode)-1))[ok]
PAIR={}
for x in range(V):
    for y in range(V):
        s2,t2,a2=cre(2*y+1); full=-np.ones(N,int); sg=np.zeros(N); full[s2]=t2; sg[s2]=a2
        s1,t1,a1=cre(2*x); f1=-np.ones(N,int); g1=np.zeros(N); f1[s1]=t1; g1[s1]=a1
        ok=(full>=0); ok[ok]=f1[full[ok]]>=0; s=ALL[ok]; PAIR[x,y]=(s,f1[full[s]],sg[s]*g1[full[s]])
doub=sum(((ALL>>(2*x))&1)*((ALL>>(2*x+1))&1) for x in range(V)); H=ALL[doub==0]; pos=-np.ones(N,int); pos[H]=np.arange(len(H))
up=sum((ALL>>(2*x))&1 for x in range(V)); dn=sum((ALL>>(2*x+1))&1 for x in range(V)); n=(up+dn)[H]
def apply(M,v,w=None):                                # A+ v in the full space; w = weight per doublon (None: no weight)
    o=np.zeros(N,complex)
    for (x,y),(s,t,a) in PAIR.items():
        if M[x,y]!=0: o[t]+=M[x,y]*a*v[s]*(1 if w is None else w**(doub[t]-doub[s]))
    return o
def dense(M):                                         # projected B+ = P A+ P / sqrt2 as a matrix, and norm^2 of the part that makes doublons
    B=np.zeros((len(H),len(H)),complex); bad=np.zeros((len(H),len(H)),complex)
    cols={}
    for (x,y),(s,t,a) in PAIR.items():
        if M[x,y]==0: continue
        c=pos[s]; k=c>=0; c=c[k]; r=t[k]; q=pos[r]; g=q>=0
        np.add.at(B,(q[g],c[g]),M[x,y]*a[k][g]/math.sqrt(2))
        for rr,cc,aa in zip(r[~g],c[~g],a[k][~g]): cols.setdefault(rr,{}); cols[rr][cc]=cols[rr].get(cc,0)+M[x,y]*aa
    for r in cols.values():
        idx=np.fromiter(r.keys(),int); val=np.fromiter(r.values(),complex); bad[np.ix_(idx,idx)]+=np.outer(val.conj(),val)
    return B,bad
def states(M,w=None):
    v=np.zeros(N,complex); v[0]=1; out=[v]
    while True:
        u=apply(M,out[-1],w)/math.sqrt(2)/len(out)
        if w is None: u[doub>0]=0
        if np.vdot(u,u).real<1e-26: return out
        out.append(u)
norm2=lambda v: np.vdot(v,v).real
cnt=dict.fromkeys("norm empty occupied comm comm_density slope low_density cs window cut modes projection order_from_norms partial_id partial_slope".split(),0); worst=dict.fromkeys(cnt,0.); ctrl=dict.fromkeys(["comm","dens","cut","modes","projection","order","hered"],0); nin=0
def test(name,val,bound):
    cnt[name]+=1; worst[name]=max(worst[name],val/bound if bound>1e-8 else 0); assert val<=bound*(1+1e-9)+1e-12,(name,val,bound)
T=int(sys.argv[1]) if len(sys.argv)>1 else 25
for t in range(T):
    if t==0: g=np.ones(6)                              # all pairs equal: the hardest case for the commutator
    elif t==1: g=np.array([0,1,0,0,0,1.])
    else: g=(rng.normal(size=6)+1j*rng.normal(size=6))*rng.choice([.2,.5,1.])**np.minimum(np.arange(6),6-np.arange(6))
    g=(g+g[(-np.arange(6))%6])/2
    M=np.array([[0 if x==y else g[(x-y)%V] for y in range(V)] for x in range(V)],complex); G2=(abs(M[0])**2).sum(); g1=abs(M[0]).sum()
    B,bad=dense(M); G=math.sqrt(G2); top=max(abs(sum(g[r]*np.exp(2j*np.pi*p*r/V) for r in range(1,V)))**2 for p in range(V)); beta=1.5*G2+top/2
    test("norm",np.linalg.norm(B,2),V*G/2); C=B.conj().T@B-B@B.conj().T; e=np.linalg.eigvalsh(C); test("comm",abs(e).max(),V*G2); ctrl["comm"]+=abs(e).max()>.2*V*G2
    for m in range(V+1):
        I=np.ix_(n==m,n==m); test("empty",np.linalg.eigvalsh((B.conj().T@B)[I])[-1],V*(V-m)*G2/4); test("occupied",np.linalg.eigvalsh((B@B.conj().T)[I])[-1],V*m*G2/4)
        test("comm_density",V*G2/2-np.linalg.eigvalsh(C[I])[0],max(beta*m,1e-9)); ctrl["dens"]+=V*G2/2-np.linalg.eigvalsh(C[I])[0]>.5*beta*m+1e-9
    S=states(M); W=[norm2(v) for v in S]; a=[0]+[k*k*W[k]/W[k-1]/V**2 for k in range(1,len(W))]+[0]
    for k in range(1,len(W)):
        test("slope",a[k]-a[k+1],G2/V); test("low_density",G2*k/V/2-beta*(k/V)**2-a[k],1e-9); w=B.conj().T@S[k][H]; test("cs",a[k]*V*V,norm2(w)/W[k])
        sub=rng.permutation(V)[:rng.integers(1,V)]; MS=np.zeros((V,V),complex); MS[sub]+=M[sub]/2; MS[:,sub]+=M[:,sub]/2; test("window",(len(sub)/V)**2*norm2(w),norm2(dense(MS)[0].conj().T@S[k][H]))
    E=rng.random((V,V))<.3; E=E|E.T; X=np.sqrt((abs(np.where(E,M,0))**2).sum(1)).sum()/2; W0=[norm2(v) for v in states(np.where(E,0,M))]
    for K in(0,1,2.5):
        x0=rng.uniform(0,3); z=sum(math.exp(-K*abs(k-x0))*q for k,q in enumerate(W)); z0=sum(math.exp(-K*abs(k-x0))*q for k,q in enumerate(W0))
        d=abs(math.log(z/z0)); test("cut",d,2*math.exp(K/2)*X); ctrl["cut"]+=d>2*math.exp(K/2)*X/20; nin+=1
    ph=np.exp(2j*np.pi*np.outer(range(V),range(V))/V); four=lambda m: ph@m[:,0]                # g_p; mean over p is g(0) = 0
    def rnd(): q=(rng.normal(size=6)+1j*rng.normal(size=6)); q=(q+q[(-np.arange(6))%6])/2; return np.array([[0 if x==y else q[(x-y)%V] for y in range(V)] for x in range(V)])
    Mz=M*rng.choice([.1,.3,1.]); lz=lambda m: math.log(sum(norm2(v) for v in states(m*math.sqrt(2)))); M2=Mz+rnd()*rng.choice([.03,.3,3.]); u=lz(Mz)
    d=abs(u-lz(M2)); b=2*np.log1p(abs(four(Mz-M2))).sum(); test("modes",d,b); ctrl["modes"]+=d>b/20
    gam=(abs(four(Mz))**2).mean(); d=np.log1p(abs(four(Mz))**2).sum()-u; b=-V*math.log(1-(gam/(1+gam))**2); assert d>=-1e-9; test("projection",d,b); ctrl["projection"]+=d>b/20
    for h in (rnd()*rng.choice([.1,.5]),Mz*.5):
        psi=sum(states(Mz*math.sqrt(2))); lin=2*np.vdot(psi[H],apply(h,psi)[H]).real/norm2(psi); lhs=u-lz(Mz-h); hh=(abs(four(h))**2).sum(); test("order_from_norms",lhs-lin,hh); ctrl["order"]+=lhs-lin>1e-6*hh
    for y in(.1,.5,1.):                                # partial projection: weight y per doubly occupied site
        S=states(M); F=[np.eye(1,N,0,dtype=complex)[0]]
        for k in range(1,V+1): F.append(apply(M,F[-1])/math.sqrt(2)/k)
        R=states(M,y); err=max(np.abs(y**doub*F[k]-(R[k] if k<len(R) else 0)).max() for k in range(V+1)); test("partial_id",err,1e-10)
        W=[norm2(y**doub*v) for v in F]; a=[0]+[k*k*W[k]/W[k-1]/V**2 if W[k-1]>1e-20 else 0 for k in range(1,V+1)]+[0]
        for k in range(1,V+1): test("partial_slope",a[k]-a[k+1],2*g1**2/V)
# a constraint that is not hereditary: exactly one electron on sites 0,1 together. P A+ (1-P) = 0 must fail for it
c=(ALL&15); c=sum((c>>b)&1 for b in range(4)); v=rng.normal(size=N)+0j; v[c==1]=0; ctrl["hered"]=np.abs(apply(M,v)[c==1]).max()
v=rng.normal(size=N)+0j; v[doub==0]=0; assert np.abs(apply(M,v)[doub==0]).max()==0
print("passed, number of tests and largest share of the bound:"); print("  "+", ".join("%s %d %.3f"%(k,cnt[k],worst[k]) for k in cnt))
print("controls that must be violated: commutator constant 0.2 instead of 1: %d of %d; half of beta: %d; cutting bound divided by 20: %d of %d; modes and projection bound divided by 20: %d, %d; order from norms without the last term: %d; non-hereditary constraint, leak %.2f"%(ctrl["comm"],T,ctrl["dens"],ctrl["cut"],nin,ctrl["modes"],ctrl["projection"],ctrl["order"],ctrl["hered"]))
assert ctrl["modes"] and ctrl["projection"] and ctrl["order"] and ctrl["comm"] and ctrl["dens"] and ctrl["cut"] and ctrl["hered"]>.1
print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

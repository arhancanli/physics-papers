"""Separately written test (full Hilbert space, eigenvalue solver). usage: python space_time_test.py SEED RUNS
modes: easy (|V| <= 2t), edge (V = 2t), control (V from 3t to 8t; here the bounds must fail). Floating point."""
# Second program, full Hilbert space, space-time: O_A at time tau, O_B at time 0; ground states and thermal states.
# m(T,S;T',S') = < |S><T|_A e^{-tau(H-E)} |S'><T'|_B >.  Tests NA signs, homogeneity, the theorem for random neutral
# operators, the 2n-point lemma (n=2,3; points at random times) E_k<=E_1^k/k!, g<=n^{2n}/n! max_pi prod G.
import sys, itertools, math, numpy as np, resource
rng=np.random.default_rng(int(sys.argv[1])); runs=int(sys.argv[2])
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
b1=np.array([[0.,1.],[0.,0.]]); I2=np.eye(2)
def op(n,d):
    M=np.eye(1)
    for x in range(n): M=np.kron(M,d.get(x,I2))
    return M
def unit(n,A,S,T):
    d={}
    for x,s,t in zip(A,S,T):
        e=np.zeros((2,2)); e[s,t]=1.; d[x]=e
    return op(n,d)
def system(mode):
    n=int(rng.integers(3,7))
    while True:
        A=np.triu(rng.random((n,n))<rng.uniform(.4,1.),1); t=np.where(A,np.exp(rng.normal(0,rng.choice([0,1.]),(n,n))),0.); t=t+t.T
        if (np.linalg.matrix_power((t>0)+np.eye(n),n)>0).all(): break
    lo,hi={'easy':(-1,1),'edge':(1,1),'control':(1.5,4)}[mode]; D=np.triu(rng.uniform(lo,hi,(n,n)),1); D=D+D.T
    bs=[op(n,{x:b1}) for x in range(n)]; ns=[b.T@b for b in bs]; H=sum(rng.normal(0,rng.choice([0,1,3]))*ns[x] for x in range(n))*1.
    H=H+np.zeros((2**n,2**n))
    for x in range(n):
        for y in range(x): H+=-t[x,y]*(bs[x].T@bs[y]+bs[y].T@bs[x])+2*D[x,y]*t[x,y]*ns[x]@ns[y]
    return n,H,bs,np.round(np.diag(sum(ns))).astype(int)
def worst(st,k,v,tag):
    if v>st.get(k,(-9.,''))[0]: st[k]=(float(v),tag)
def one(mode,st,r):
    n,H,bs,num=system(mode); e,v=np.linalg.eigh(H); ground=rng.random()<.6; N=int(rng.integers(1,n))
    if ground:
        idx=np.where(num==N)[0]; ee,vv=np.linalg.eigh(H[np.ix_(idx,idx)]); E=ee[0]; f=np.zeros(2**n); f[idx]=np.abs(vv[:,0]); L=f[None,:]; Rr=f[:,None]
    else:
        beta=float(rng.choice([.3,1.,3.])); E=e[0]; h=(v*np.exp(-beta*(e-E)))@v.T; Zt=np.trace(h)
    U=lambda t:(v*np.exp(-t*(e-E)))@v.T
    tau=float(rng.choice([0.,.2,.7,2.])); 
    if not ground: tau=min(tau,beta)
    def corr(ops):  # ops: list of (time,matrix), decreasing time; returns <...>
        if ground:
            x=Rr
            for k in range(len(ops)-1,-1,-1):
                x=ops[k][1]@x
                if k: x=U(ops[k-1][0]-ops[k][0])@x
            return float((L@x)[0,0])
        M=ops[0][1]
        for k in range(1,len(ops)): M=M@U(ops[k-1][0]-ops[k][0])@ops[k][1]
        return float(np.sum(M*(U(beta-ops[0][0]+ops[-1][0])).T)/Zt)
    a=int(rng.integers(1,3 if n<4 else 4)); bb=int(rng.integers(1,3)); A=list(rng.choice(n,min(a,n),replace=False)); rest=[x for x in range(n) if tau>0 or x not in A]
    if not rest: return
    B=list(rng.choice(rest,min(bb,len(rest)),replace=False)); a,bb=len(A),len(B)
    ca=list(itertools.product(itertools.product((0,1),repeat=a),repeat=2)); cb=list(itertools.product(itertools.product((0,1),repeat=bb),repeat=2)) # (T,S)
    ua=[unit(n,A,S,T) for T,S in ca]; ub=[unit(n,B,S,T) for T,S in cb]
    if ground:
        la=np.array([(L@x)[0] for x in ua]); rb=np.array([(x@f) for x in ub]); m=la@U(tau)@rb.T
    else:
        ut,ur=U(tau),U(beta-tau); la=np.array([(ur@x@ut).ravel() for x in ua]); rb=np.array([x.T.ravel() for x in ub]); m=la@rb.T/Zt
    xa=np.array([list(T)+[1-s for s in S] for T,S in ca],float); xb=np.array([list(T)+[1-s for s in S] for T,S in cb],float)
    qa=xa.sum(1)-a; qb=xb.sum(1)-bb; tag=f"{mode} r{r} n{n} {'G N%d'%N if ground else 'T%.1f'%beta} tau{tau} |A|{a} |B|{bb}"
    worst(st,'inhom',np.abs(m[np.abs(qa[:,None]+qb[None,:])>.5]).max(),tag); worst(st,'neg',-m.min(),tag)
    wp,wm=m[qa==1].sum(),m[qa==-1].sum()
    if min(wp,wm)<1e-9 or max(wp,wm)>1e6: st['skipped']=(st.get('skipped',(0,''))[0]+1,'weights below 1e-9 or above 1e6'); return
    s=math.sqrt(wm/wp); m=m*(s**qa)[:,None]
    Z=m.sum(); p=m/Z; x1=np.concatenate([p.sum(1)@xa,p.sum(0)@xb]); Cc=xa.T@p@xb-np.outer(x1[:2*a],x1[2*a:])
    worst(st,'NA',Cc.max(),tag); W=float((m*(qa**2)[:,None]).sum())
    Gm=sum(corr([(tau,bs[x].T),(0.,bs[y])]) for x in A for y in B); Gp=sum(corr([(tau,bs[x]),(0.,bs[y].T)]) for x in A for y in B); Sg=math.sqrt(Gp*Gm)
    for _ in range(4):
        kind=rng.integers(3); OA=rng.normal(size=len(ca)) if kind else rng.choice([-1.,1.],len(ca)); OB=rng.normal(size=len(cb)) if kind else rng.choice([-1.,1.],len(cb))
        if kind==2: OA=OA*(rng.random(len(ca))<.3); OB=OB*(rng.random(len(cb))<.3)
        OA=OA*(qa==0); OB=OB*(qb==0); da=np.array([float(T==S) for T,S in ca]); db=np.array([float(T==S) for T,S in cb])
        OA=OA-(OA@m@db)*da; OB=OB-(da@m@OB)*db; l=np.abs(OA).max()*np.abs(OB).max()
        if min(np.abs(OA).max(),np.abs(OB).max())<1e-6: continue   # multiples of the identity: only rounding is left
        c=abs(OA@m@OB)/l; worst(st,'T:cov-bound',c-(W+Z*W*W),tag); worst(st,'cov/Sigma',c/Sg,tag)
    if a==2 and bb==2:
        kA=np.array([float(T!=S and sum(T)==sum(S)) for T,S in ca]); kB=np.array([float(T!=S and sum(T)==sum(S)) for T,S in cb]); dA=np.array([float(T==S) for T,S in ca]); dB=np.array([float(T==S) for T,S in cb])
        worst(st,'K:cov/Sigma',abs(kA@m@kB-(kA@m@dB)*(dA@m@kB))/Sg,tag); worst(st,'Kcount',0.,tag); st['nK']=(st.get('nK',(0,''))[0]+1,'')
    if a<=2 and bb<=2: worst(st,'W-(2S+2S^2)',W-(2*Sg+2*Sg*Sg),tag)
    # 2n-point lemma
    k=int(rng.integers(2,4)); pts=[]; tmax=2. if ground else beta
    while len(pts)<2*k:
        q=(int(rng.integers(n)),float(rng.choice([0.,.5,1.]))*tmax)
        if q not in pts: pts.append(q)
        if 3*n<2*k: return
    ty=[1]*k+[0]*k; order=sorted(range(2*k),key=lambda i:-pts[i][1]); g={}
    Id=np.eye(2**n)
    for R in itertools.chain.from_iterable(itertools.combinations(range(k),j) for j in range(k+1)):
        for S in itertools.combinations(range(k,2*k),len(R)):
            on=set(R)|set(S); g[R,S]=corr([(pts[i][1],(bs[pts[i][0]].T if ty[i] else bs[pts[i][0]]) if i in on else Id) for i in order])
    al=np.exp(rng.normal(0,1,2*k)); Ek=[sum(val*np.prod(al[list(R)+list(S)]) for (R,S),val in g.items() if len(R)==j) for j in range(k+1)]
    for j in range(2,k+1): worst(st,f'E{j}/(E1^{j}/{j}!)',Ek[j]/(Ek[1]**j/math.factorial(j)),tag)
    Mx=max(np.prod([g[(i,),(k+pi[i],)] for i in range(k)]) for pi in itertools.permutations(range(k)))
    if Mx>1e-12: worst(st,f'g{2*k}/max_pi',g[tuple(range(k)),tuple(range(k,2*k))]/Mx,tag)
for mode in ('easy','edge','control'):
    st={}
    for r in range(runs):
        one(mode,st,r)
        assert peak()<280
    print(mode,'runs',runs,f'peak {peak():.0f} MB')
    for k,(v,tag) in st.items(): print(f"   {k:16s} {v:+.3e}  [{tag}]")

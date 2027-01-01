# Theorem 2 with creators and annihilators at arbitrary imaginary times, grand canonical states, all matrices exact; fixed N at T > 0 only as an observation.
import numpy as np, sys, resource
rng=np.random.default_rng(20270101)
def ops(n):
    a=np.array([[0,1.],[0,0]]); return [np.kron(np.kron(np.eye(2**i),a),np.eye(2**(n-i-1))) for i in range(n)]
def expm(w,U,s): return (U*np.exp(-s*w))@U.T
bad=np.zeros(3,int); tot=np.zeros(3,int); mx=np.full(3,-9.); M=int(sys.argv[1])
for tr in range(M):
    n=int(rng.integers(3,6)); b=ops(n); num=[x.T@x for x in b]; out=tr%2; H=np.zeros((2**n,2**n))
    for i in range(n):
        H+=rng.normal()*rng.choice([0,1,3])*num[i]
        for j in range(i):
            t=rng.choice([0,rng.random(),1]); 
            V=2*t*rng.choice([1,-1,rng.uniform(-1,1)])*(1 if not out else rng.uniform(1.5,3)); H+=-t*(b[i].T@b[j]+b[j].T@b[i])+V*num[i]@num[j]
    beta=rng.choice([.2,1,4]); w,U=np.linalg.eigh(H); w-=w[0]; Z=np.exp(-beta*w).sum()
    # two creators and m annihilators at random times (coincident times and sites included)
    m=int(rng.integers(2,6)); tm=beta*np.array([rng.choice([0,rng.random()]) for _ in range(2+m)]); s=rng.integers(0,n,2+m)
    if rng.random()<.3: tm[:]=0
    def cor(lst):   # lst of indices, later time to the left, at equal time b* left of b
        lst=sorted(lst,key=lambda i:(tm[i],i>=2 and -1 or 1)); X=np.eye(2**n); last=0.
        for i in lst: X=(b[s[i]].T if i<2 else b[s[i]])@expm(w,U,tm[i]-last)@X; last=tm[i]
        return np.trace(expm(w,U,beta-last)@X)/Z
    G=np.array([[cor([i,2+j]) for j in range(m)] for i in range(2)]); g2=np.array([[cor([0,1,2+j,2+l]) if j!=l else 0. for l in range(m)] for j in range(m)])
    # b(q)b(q')=b(q)^2=0 only for the same operator; equal site at different time is a different operator and is kept
    A=(np.outer(G[0],G[1])+np.outer(G[1],G[0]))/2-(g2+g2.T)/4; e=np.linalg.eigvalsh(A); sc=abs(A).max()+1e-300
    r=-e[0]/sc if sc>1e-13 else 0; c=out; tot[c]+=1; mx[c]=max(mx[c],r); bad[c]+=r>1e-9
print('thermal Theorem 2: |V|<=2t: %d systems, %d violated, largest violation %.1e; outside: %d systems, %d violated, %.2e'%(tot[0],bad[0],mx[0],tot[1],bad[1],mx[1]))
# canonical thermal: translation-invariant complete families on rings 4..6, 2x3: sign of P_k at fixed N, and Theorem 2 at fixed N
wc=-9;wl=None
for n in (4,5,6):
    b=ops(n); num=[x.T@x for x in b]; Nt=sum(num).diagonal()
    for D in (-1,-.5,0,.5,1):
      for ext in (0,1):   # ext: second-neighbour hopping .5 with the same ratio
        H=np.zeros((2**n,2**n)); bonds=[(i,(i+d)%n,c) for i in range(n) for d,c in ((1,1.),(2,.5*ext)) if c and not(n==4 and d==2 and i>1)]
        for i,j,t in bonds: H+=-t*(b[i].T@b[j]+b[j].T@b[i])+2*t*D*num[i]@num[j]
        b0=sum(b)/n**.5; L=(b0@b0).T
        for N in range(2,n+1):
            I=np.nonzero(Nt==N)[0]; w,U=np.linalg.eigh(H[np.ix_(I,I)]); w-=w[0]
            for beta in (.05,.3,1,3,10):
                r=(U*np.exp(-beta*w))@U.T; r/=np.trace(r)
                for k in range(1,n//2+1):
                    q=2*np.pi*k/n; v=sum(np.cos(q*x)*b[x] for x in range(n)); p=(r*(L@v@v)[np.ix_(I,I)].T).sum()
                    if p>wc: wc=p; wl=(n,D,ext,N,beta,k)
print('fixed N, T>0, rings 4-6: largest <b0*^2 b(v)^2> = %.2e at'%wc,wl)
ok=bad[0]==0 and bad[1]>0; print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),'| ALL AS STATED' if ok else '| FAILED'); sys.exit(0 if ok else 1)

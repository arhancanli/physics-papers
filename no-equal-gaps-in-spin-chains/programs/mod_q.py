# Exact certificate: are all sums E_i+E_j (i<=j) of one translation invariant H distinct?  Arithmetic in F_q, q = 1 mod 4, sqrt(-1) in F_q.
# The polynomial with roots E_i+E_j is squarefree mod q  =>  the discriminant G_N is not identically zero.
import numpy as np, sys, resource, time
q=67108837
def isp(n): return all(n%d for d in range(2,int(n**.5)+1))
while not(q%4==1 and isp(q)): q-=1
I=next(pow(g,(q-1)//4,q) for g in range(2,99) if pow(g,(q-1)//2,q)==q-1); inv=lambda a:pow(int(a)%q,q-2,q)
X=np.array([[0,1],[1,0]]);Y=np.array([[0,q-I],[I,0]]);Z=np.array([[1,0],[0,q-1]]);E=np.eye(2,dtype=int); P=[E,X,Y,Z]
def ham(N,terms):
    D=2**N; H=np.zeros((D,D),dtype=np.int64); idx=np.arange(D)
    for word,co in terms:
        for x in range(N):
            r=idx.copy(); v=np.full(D,co%q,dtype=np.int64)
            for s,w in enumerate(word):
                if w==0: continue
                b=(x+s)%N; bit=(idx>>b)&1
                if w==1: r^=(1<<b)
                if w==2: r^=(1<<b); v=v*np.where(bit==0,I,q-I)%q
                if w==3: v=v*np.where(bit==0,1,q-1)%q
            H[r,idx]=(H[r,idx]+v)%q
    return H
def squarefree(H):
    D=len(H); M=D*(D+1)//2; p=np.zeros(M+1,dtype=np.int64); p[0]=D; A=np.eye(D,dtype=np.int64)
    for n in range(1,D+1): A=A@H%q; p[n]=np.trace(A)%q
    e=np.zeros(D+1,dtype=np.int64); e[0]=1
    for n in range(1,D+1):
        s=(e[n-1::-1][:n]*p[1:n+1]%q)*np.where(np.arange(1,n+1)%2==1,1,q-1)%q; e[n]=int(s.sum())%q*inv(n)%q
    rec=e[1:]*np.where(np.arange(1,D+1)%2==1,1,q-1)%q
    for n in range(D+1,M+1): p[n]=int((rec*p[n-1:n-D-1:-1]%q).sum())%q
    f=1; F=[1]; 
    for n in range(1,M+1): f=f*n%q; F.append(f)
    g=inv(F[-1]); G=[0]*(M+1)
    for n in range(M,-1,-1): G[n]=g; g=g*n%q
    F=np.array(F,dtype=np.int64); G=np.array(G,dtype=np.int64); w=p*G%q; S=np.zeros(M+1,dtype=np.int64); two=1; h=inv(2)
    for n in range(M+1):
        S[n]=(int((w[:n+1]*w[n::-1]%q).sum())%q*int(F[n])+two*int(p[n]))%q*h%q; two=two*2%q
    e=np.zeros(M+1,dtype=np.int64); e[0]=1; sg=np.where(np.arange(1,M+1)%2==1,1,q-1); T=S[1:]*sg%q
    for n in range(1,M+1): e[n]=int((e[n-1::-1][:n]*T[:n]%q).sum())%q*inv(n)%q
    a=e*np.where(np.arange(M+1)%2==0,1,q-1)%q   # a[0] leading
    b=a[:-1]*(np.arange(M,0,-1)%q)%q
    while True:   # Euclid, leading coefficient first
        nz=np.nonzero(b)[0]
        if len(nz)==0: return M,len(a)-1
        b=b[nz[0]:]; b=b*inv(b[0])%q
        if len(b)==1: return M,0
        a=a.copy()
        k=0
        while len(a)-k>=len(b):
            c=int(a[k]); 
            if c: a[k:k+len(b)]=(a[k:k+len(b)]-c*b)%q
            k+=1
        a,b=b,a[k:]
rng=np.random.default_rng(7); R=lambda:int(rng.integers(1,q))
def words(k): 
    import itertools
    return [w for w in itertools.product(range(4),repeat=k) if w[0]!=0]
def generic(k): return [(w,R()) for w in words(k)]
def tilted(D=True,X=True):   # J(XX+YY) + D(XY-YX) + h Z + g X : the family of Theorem 1
    a,b=R(),R(); t=[((1,1),a),((2,2),a),((3,),R())]
    if D: t+=[((1,2),b),((2,1),q-b)]
    if X: t+=[((1,),R())]
    return t
def mirror(k): 
    t=[]; 
    for w in words(k): c=R(); t+=[(w,c)]; W=list(w)+[0]*(k-len(w)); t+=[(tuple(W[::-1]),c)]
    return t
def two_layers(N,lay,g):   # two qubits per site: a free chain in each layer, coupled by g X^(1)_x X^(2)_x
    n=2*N; D=2**n; H=np.zeros((D,D),dtype=np.int64); idx=np.arange(D)
    def add(ops,co):
        r=idx.copy(); v=np.full(D,co%q,dtype=np.int64)
        for b,w in ops:
            bit=(idx>>b)&1
            if w==1: r^=(1<<b)
            if w==2: r^=(1<<b); v=v*np.where(bit==0,I,q-I)%q
            if w==3: v=v*np.where(bit==0,1,q-1)%q
        H[r,idx]=(H[r,idx]+v)%q
    for x in range(N):
        y=(x+1)%N
        for l,(a,b,h) in enumerate(lay): u,w=2*x+l,2*y+l; add([(u,1),(w,1)],a); add([(u,2),(w,2)],a); add([(u,1),(w,2)],b); add([(u,2),(w,1)],q-b); add([(u,3)],h)
        if g: add([(2*x,1),(2*x+1,1)],g)
    return H
t0=time.time(); bad=0
for name,g in (('two qubits per site',R()),('CONTROL two qubits, g=0',0)):
    M,d=squarefree(two_layers(3,[(R(),R(),R()),(R(),R(),R())],g)); bad+=(d==0)!=(g!=0); print('N=3 %-26s pair sums %6d  repeated-root degree %5d  %s'%(name,M,d,'NO EQUAL GAPS (exact)' if d==0 else 'EQUAL GAPS'),flush=True)
for N in map(int,(sys.argv[1] if len(sys.argv)>1 else '3,4,5,6,7,8').split(',')):
    L=[('XX + DM + Z + X (family)',tilted()),('generic range 2',generic(2)),('generic range 3',generic(3)),('CONTROL no X field (free)',tilted(X=False)),('CONTROL no DM (mirror)',tilted(D=False))]
    if N==8: L=L[:2]
    for name,t in L:
        M,g=squarefree(ham(N,t)); bad+=(g==0)!=(not name.startswith('CONTROL') and (N>4 or '3' in name)); print('N=%d %-26s pair sums %6d  repeated-root degree %5d  %s  %.0fs'%(N,name,M,g,'NO EQUAL GAPS (exact)' if g==0 else 'EQUAL GAPS',time.time()-t0),flush=True)
print('q',q,'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
print('unexpected results:',bad); sys.exit(bad>0)

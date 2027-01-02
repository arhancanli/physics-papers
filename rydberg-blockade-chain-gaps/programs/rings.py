# Exact small rings, written from the statement alone (floating point, evidence and controls, not part of the proof).
# H = (1/2) sum P sx P - De sum n on the words of N letters without neighbouring 1 (Om = 1). usage: rings.py LARGEST_N
import numpy as np,sys
NM=int(sys.argv[1]) if len(sys.argv)>1 else 16
V1=24/2.                                               # force of neighbours / Om in the experiment with 51 atoms (24 MHz against 2 MHz)
def blocks(N,diag,blockade=True):
    """{q: matrix} for the momenta q = 0..N/2; diag(word as 0/1 array of all words) -> energies"""
    w=np.arange(2**N); rot=((w<<1)|(w>>(N-1)))&(2**N-1)
    if blockade: w=w[(w&rot)==0]
    W=w.copy(); best=w.copy(); d=np.zeros(len(w),int); x=w.copy()
    for k in range(1,N):
        x=((x<<1)|(x>>(N-1)))&(2**N-1); m=x<best; best[m]=x[m]; d[m]=k                     # T^d w = rep
    reps=np.unique(best); at=-np.ones(2**N,int); at[w]=np.arange(len(w)); ri={r:i for i,r in enumerate(reps)}
    per=np.array([next(k for k in range(1,N+1) if ((r<<k)|(r>>(N-k)))&(2**N-1)==r) for r in reps.tolist()])
    bits=((reps[:,None]>>np.arange(N))&1).astype(float); E=diag(bits); col=np.array([ri[b] for b in best.tolist()]); out={}
    a=np.repeat(np.arange(len(reps)),N); t=(reps[:,None]^(1<<np.arange(N))).ravel(); ok=at[t]>=0; a=a[ok]; j=at[t[ok]]; b=col[j]; dd=d[j]
    for q in range(N//2+1):
        keep=(q*per)%N==0; ph=np.exp(2j*np.pi*q*dd/N); M=np.zeros((len(reps),)*2,complex); np.add.at(M,(b,a),.5*np.sqrt(per[a]/per[b])*ph); M=M[np.ix_(keep,keep)]+np.diag(E[keep])
        assert abs(M-M.conj().T).max()<1e-12; out[q]=M.real if q in (0,N/2) else M
    return out
def spec(N,diag,blockade=True):
    e=[];q=[]
    for k,M in blocks(N,diag,blockade).items():
        z=np.linalg.eigvalsh(M); m=1 if k in (0,N/2) else 2; e+=list(np.repeat(z,m)); q+=[k]*(m*len(z))
    i=np.argsort(e); return np.array(e)[i],np.array(q)[i]
atoms=lambda De:(lambda b:-De*b.sum(1))
def tail(De,rs): return lambda b:-De*b.sum(1)+sum(V1/r**6*(b*np.roll(b,r,1)).sum(1)*(.5 if 2*r==b.shape[1] else 1) for r in rs)
bad=0
print('1. Rings without tail: E1-E0, E2-E0, momentum of E1 in units of pi')
for De in (-10,-3,0,.1,.25,.4,.655,.9,1.1,1.25,2,5,50):
    l=[]
    for N in sorted({8,12,NM-2,NM}):
        e,q=spec(N,atoms(De)); l.append('%d: %.5f %.5f'%(N,e[1]-e[0],e[2]-e[0])); w=e[1]-e[0]<1e-9; wrong=(sorted(q[:2])!=[0,N//2]) if w else (q[0]!=0 or q[1]!=N//2); bad+=wrong      # w: the two lowest levels agree to rounding, their order is not seen
        if wrong or (w and (q[0]!=0)): print('   De %g N %d: momenta %d %d of the two lowest, E1-E0 %.1e, E2-E1 %.1e %s'%(De,N,q[0],q[1],e[1]-e[0],e[2]-e[1],'WRONG' if wrong else 'order lost in rounding'))
        if De<=.25: bad+=e[1]-e[0]<(.119 if De>-10 else .099*abs(De))
        if De>=1.1: bad+=e[2]-e[0]<.067
    print('   De %6.3f  '%De+' | '.join(l))
for De in (-4,-.5,.1,.25):
    for N in (9,13,NM-1):
        e,q=spec(N,atoms(De)); bad+=e[1]-e[0]<.119
rng=np.random.default_rng(5); c=deg=0
for N in (4,6,8,10,12):
    for De in rng.uniform(-6,6,40):
        e,q=spec(N,atoms(De)); c+=1; z=q[np.abs(e-e[1])<1e-11]; bad+=not (N//2 in z); deg+=e[1]-e[0]<1e-9
print('   %d random cases with even N from 4 to 12: lowest excited level contains momentum pi; in %d of them E1-E0 is below 1e-9; wrong so far %d'%(c,deg,bad))
print('2. Order of the lemma about momentum pi')
def full(N,De):
    w=[x for x in range(2**N) if not x&(((x<<1)|(x>>(N-1)))&(2**N-1))]; ix={x:i for i,x in enumerate(w)}; H=np.zeros((len(w),)*2)
    for i,x in enumerate(w):
        H[i,i]=-De*bin(x).count('1')
        for j in range(N):
            if x^(1<<j) in ix: H[i,ix[x^(1<<j)]]=-.5
    return np.array(w),ix,H
def lattice(N,De,stag):
    w,ix,H=full(N,De); m=sum(1<<j for j in range(1,N,2)) if stag else 0; a=w^m; e,v=np.linalg.eigh(H); p=np.abs(v[:,0]); u=v[:,1]/v[:,0]; f=0; g=[0,0]
    for i in range(len(w)):
        for j in range(i):
            x,y=(a[i]&a[j])^m,(a[i]|a[j])^m
            if x not in ix or y not in ix: f+=1; continue
            if p[ix[x]]*p[ix[y]]<p[i]*p[j]*(1-1e-9): f+=1
            if (a[i]&a[j])==a[j] : g[0]+=u[i]<u[j]-1e-9; g[1]+=u[i]>u[j]+1e-9
    return f,min(g)
for N in (4,6,8,10):
    for De in (-3,0,.655,2): f,g=lattice(N,De,True); bad+=f>0 or g>0
f,g=lattice(8,.655,False); print('   pairs of words that break the lattice condition or the monotone second state: 0 expected, wrong so far %d; control with the plain order: %d %d broken'%(bad,f,g)); bad+=not(f>0 and g>0)
print('3. The doubling rules against exact rings')
Z={}
def lz(N,De,b):
    if (N,De) not in Z: Z[N,De]=spec(N,atoms(De))[0]
    e=Z[N,De]; return -b*e[0]+np.log(np.exp(-b*(e-e[0])).sum())
T=lambda N,De,b: np.exp(lz(N,De,2*b)-2*lz(N,De,b)); f=lambda u:u*u/2/(1-u)**2
for De,b in ((-3,1.5),(-1,2.),(0,3.),(.25,4.)):
    p=1-np.exp(lz(8,De,b)-2*lz(4,De,b)); q=1-T(8,De,b); p1=f(1-(1-q)*(1-p)**2); q1=f(1-(1-p1)*(1-q)**2); P=1-np.exp(lz(16,De,2*b)-2*lz(8,De,2*b)); Q=1-T(16,De,2*b); bad+=P>p1 or Q>q1
    print('   one level De %5.2f b %.1f: p %.5f q %.5f -> bound %.5f %.5f, exact %.5f %.5f'%(De,b,p,q,p1,q1,P,Q))
print('4. What the tail of the force does (floating point, Om = 1, V(r) = %g/r^6)'%V1)
for De in (-1,0,.25,.5,.655,.85,1.1,1.5,2.5):
    l=[]
    for N in (12,16):
        for d in (atoms(De),tail(De,range(2,N//2+1))): e,_=spec(N,d); l.append('%.3f %.3f'%(e[1]-e[0],e[2]-e[0]))
    e,_=spec(10,tail(De,range(1,6)),False); e0,_=spec(10,atoms(De)); print('   De %6.3f  N 12: %s, with tail %s | N 16: %s, with tail %s | N 10: %.3f %.3f, all forces and no blockade %.3f %.3f'%((De,)+tuple(l)+(e0[1]-e0[0],e0[2]-e0[0],e[1]-e[0],e[2]-e[0])))
print('RESULT rings',"OK" if not bad else 'FAIL %d'%bad)

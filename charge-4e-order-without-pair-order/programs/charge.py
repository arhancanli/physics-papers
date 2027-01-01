# Program A: exact diagonalisation in the charge basis, blocks of fixed total charge.
# H = sum U(n-q)^2 + D*[n odd] - J sum cos2(tx-ty) - K sum cos(tx-ty) on a ring of L sites; flux = phase a per closing bond (pair units)
import numpy as np, itertools, sys, resource
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def rotor(L,M,U,D,J,K,q,a=0.0,W=0.0,N0=0,vec=True):
    """list of (N,evals,evecs,basis)"""
    c=2*np.rint(q/2).astype(int); blocks={}
    for d in itertools.product(range(-M,M+1),repeat=L):
        n=tuple(int(c[i]+d[i]) for i in range(L)); blocks.setdefault(sum(n),[]).append(n)
    out=[]
    for N,B in blocks.items():
        ix={n:i for i,n in enumerate(B)}; A=np.array(B); H=np.zeros((len(B),)*2,complex if a else float)
        H[np.diag_indices(len(B))]=(U*(A-q)**2+D*(A%2)).sum(1)+W*(N-N0)**2
        for i in range(L):
            j=(i+1)%L; ph=np.exp(1j*a) if (a and j==0) else 1.0
            for s,amp,p in ((1,K/2,ph),(2,J/2,ph*ph)):
                if amp==0: continue
                for n,k in ix.items():
                    m=list(n); m[i]+=s; m[j]-=s; r=ix.get(tuple(m))
                    if r is not None: H[r,k]-=amp*p; H[k,r]-=amp*np.conj(p)
        w,v=np.linalg.eigh(H) if vec else (np.linalg.eigvalsh(H),None); out.append((N,w,v,A if vec else None))
    return out
def rotor2(L,M,U,J,q,a,odd):
    import itertools as I
    bl={}
    for n in I.product(*[[k for k in range(-M-1,M+2) if k%2==(1 if i in odd else 0)] for i in range(L)]): bl.setdefault(sum(n),[]).append(n)
    out=[]
    for N,B in bl.items():
        ix={n:i for i,n in enumerate(B)}; A=np.array(B); H=np.diag((U*(A-q)**2).sum(1)).astype(complex)
        for i in range(L):
            j=(i+1)%L; p=np.exp(2j*a) if j==0 else 1
            for n,k in ix.items():
                m=list(n); m[i]+=2; m[j]-=2; r=ix.get(tuple(m))
                if r is not None: H[r,k]-=J/2*p; H[k,r]-=J/2*np.conj(p)
        out.append(np.linalg.eigvalsh(H))
    return out
def free(S,T):
    e=min(w[0] for _,w,_,_ in S)
    return e if T==0 else e-T*np.log(sum(np.exp(-(w-e)/T).sum() for _,w,_,_ in S))
def corr(S,T,s,x,y):
    """<exp(i s (tx-ty))>"""
    e=min(w[0] for _,w,_,_ in S); Z=C=0.0
    for N,w,v,A in S:
        p=(np.abs(w-e)<1e-9).astype(float) if T==0 else np.exp(-(w-e)/T)
        keep=p>1e-14
        if not keep.any(): continue
        Z+=p.sum(); ix={tuple(n):i for i,n in enumerate(A)}
        src,dst=[],[]
        for n,i in ix.items():
            m=list(n); m[x]+=s; m[y]-=s; r=ix.get(tuple(m))
            if r is not None: src.append(i); dst.append(r)
        V=v[:,keep]; C+=((V[dst].conj()*V[src]).sum(0).real*p[keep]).sum()
    return C/Z
def ising(L,K,G,T,anti=False):
    n=2**L; st=1-2*((np.arange(n)[:,None]>>np.arange(L))&1); H=np.zeros((n,n))
    b=np.ones(L); b[-1]=-1 if anti else 1
    H[np.diag_indices(n)]=-K*(b*st*np.roll(st,-1,1)).sum(1)
    for i in range(L): H[np.arange(n),np.arange(n)^(1<<i)]-=G
    w,v=np.linalg.eigh(H); p=(w-w[0]<1e-9)*1.0 if T==0 else np.exp(-(w-w[0])/T)
    F=w[0] if T==0 else w[0]-T*np.log(p.sum())
    return F, np.einsum('ia,ix,iy,a->xy',v**2,st,st,p/p.sum(),optimize=True)
def loopbound(L,K,m,T):
    A=np.roll(np.eye(L),1,0)+np.roll(np.eye(L),-1,0); w,v=np.linalg.eigh(A)
    c=1 if T==0 else 1-np.exp(-m/T); k2=m*m-2*m*c*K*w
    if m<=0 or k2.min()<=0: return None
    k=np.sqrt(k2); f=m*c/k*(1 if T==0 else 1/np.tanh(k/2/T)); return (v*f)@v.T
bad={k:0 for k in 'pairs_loop pairs_ising quartet flux_ising flux_loop flux_pos gap odd_lemma fixedN_order'.split()}; cnt=dict(bad); wid=dict.fromkeys(bad,9e9)
ctl={k:0 for k in 'GammaDouble U_not_4U ising_half_K'.split()}
def test(k,lo,hi):
    cnt[k]+=1; wid[k]=min(wid[k],hi-lo); bad[k]+= lo>hi+1e-7
for it in range(int(sys.argv[2]) if len(sys.argv)>2 else 40):
    L=int(rng.choice([3,4])); M=7 if L==3 else 4; U=rng.uniform(.6,1.5); J=rng.uniform(0,1.5); K=rng.uniform(.02,.8)
    T=float(rng.choice([0,0,.3,.8])); zero=rng.random()<.5; q=np.zeros(L) if zero else rng.choice([rng.uniform(-1,1,L),np.ones(L),np.full(L,rng.uniform(-1,1))])
    D=rng.uniform(0,2)*(U+4*K)+(0 if rng.random()<.3 else U)
    S=S0=Sx=SN=None; S=rotor(L,M,U,D,J,K,q); S0=rotor(L,M,U,1e4,J,0,np.zeros(L))  # D large, K=0: even rotors = rotor(4U,J)
    g=corr(S,T,1,0,1); g2=corr(S,T,2,0,1); test('quartet',corr(S0,T,2,0,1),g2); cs=(L,U,D,J,K,T,q); g2<corr(S0,T,2,0,1)-1e-7 and print('CASE',repr([L,U,D,J,K,T]+list(map(float,q))),'M',M)
    # control: compare with a rotor of charging energy U (not 4U) hopping J
    Sx=rotor(L,M,U/4,1e4,J,0,np.zeros(L)); ctl['U_not_4U']+=corr(Sx,T,2,0,1)>g2+1e-6
    Fp=free(rotor(L,M,U,D,J,K,q,np.pi,vec=False),T)-free(S,T); test('flux_pos',0,Fp)
    a=rng.uniform(.1,3); Fa=abs(free(rotor(L,M,U,D,J,K,q,a+np.pi,vec=False),T)-free(rotor(L,M,U,D,J,K,q,a,vec=False),T))
    if zero:
        F0,C=ising(L,K,D/2,T); F1,_=ising(L,K,D/2,T,True); test('pairs_ising',g,C[0,1]); test('flux_ising',Fp,F1-F0); test('flux_ising',Fa,F1-F0)
        _,C2=ising(L,K,D,T); ctl['GammaDouble']+=g>C2[0,1]+1e-6
        _,C3=ising(L,K/2,D/2,T); ctl['ising_half_K']+=g>C3[0,1]+1e-6
    m=D-U; B=loopbound(L,K,m,T)
    if B is not None:
        test('pairs_loop',g,B[0,1])
        if T==0:
            E={N:w[0] for N,w,_,_ in S}; N0=min(E,key=E.get); kap=np.sqrt(m*(m-4*K))
            test('gap',kap,min(E.get(N0+1,9e9),E.get(N0-1,9e9))-E[N0])
            x=4*K/m; b=5*K*x**(L-1)*((1.573+(J+K)/U)*L+np.log(3))/(1-x); test('flux_loop',Fp,b); test('flux_loop',Fa,b)
    # Lemma S: odd on islands 0 (and 1), K=0 there, against even; static free energies at a twist a; here K=0 everywhere
    Tq=T if T>0 else .3; res=[]
    for odd in ((),(0,),(0,1)):
        R=rotor2(L,M,U,J,q,a,odd); res.append(-Tq*np.log(sum(np.exp(-w/Tq).sum() for w in R)))
    test('odd_lemma',res[0]-U,res[1]); test('odd_lemma',res[0]-2*U,res[2])
    N0=2*int(rng.integers(-1,3)); SN=rotor(L,M,U,D,J,K,q,0.0,1e5,N0); test('fixedN_order',corr(S0,0,2,0,1),corr(SN,0,2,0,1))
    if peak()>280: print('STOP memory',peak()); sys.exit(3)
for k in bad: print(f'{k:12s} cases {cnt[k]:4d} violations {bad[k]} smallest margin {wid[k]:.2e}')
print('controls (each must be > 0):',{k:int(v) for k,v in ctl.items()},' peak MB %.0f'%peak())

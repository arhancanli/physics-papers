# ring.py : blocks of the extended Hubbard ring of L sites read as a periodic spin ladder (Jordan-Wigner, hopping +1 in the spin picture), all energies relative to the charge-ordered state:
#   Ht = T + V*c1 - (U/2)*c0,  c1 = sum (1+q_i q_(i+1)), c0 = number of sites with q = 0, q = n-1.  c1 >= c0 on every ring (Lemma 1), so Ht grows along the cone dV >= max(dU/2,0).
# Symmetries: shift T (momentum k), swap of the spins (Nu=Nd), particle-hole times swap (Nu+Nd=L). Blocks are sparse, diagonals kept as two integer arrays: one build, many (U,V).
import numpy as np, scipy.sparse as sp, itertools, math
def configs(L,a): return np.array(sorted(sum(1<<i for i in c) for c in itertools.combinations(range(L),a)),dtype=np.int64)
def pop(x,L): return sum((x>>i)&1 for i in range(L))
class Sector:
    def __init__(s,L,a,b):
        s.L,s.a,s.b=L,a,b; M=(1<<L)-1; u=configs(L,a); d=configs(L,b); S=(u[:,None]|(d[None,:]<<L)).ravel(); S.sort(); s.S=S
        sw=[0,1] if a==b else [0]; ph=[0,1] if a+b==L else [0]; s.sw,s.ph=sw,ph
        rot=lambda x:((x<<1)&M)|(x>>(L-1))
        best=S.copy(); gi=np.zeros(len(S),int); s.G=[]; stab=[]
        for w in sw:
            for p in ph:
                U,D=S&M,S>>L
                if w: U,D=D,U
                if p: U,D=D^M,U^M           # particle-hole on both species, then swap: (a,b) -> (L-b,L-a) = (a,b)
                for r in range(L):
                    im=U|(D<<L); m=im<best; best[m]=im[m]; gi[m]=len(s.G); s.G.append((r,w,p)); stab.append(im==S); U,D=rot(U),rot(D)
        rep=best==S; s.R=S[rep]; s.st=np.array([x[rep] for x in stab]); s.ix=np.searchsorted(s.R,best); s.gi=gi
        U,D=s.R&M,s.R>>L; q=np.array([((U>>i)&1)+((D>>i)&1)-1 for i in range(L)]); s.c1=(1+q*np.roll(q,-1,0)).sum(0); s.c0=(q==0).sum(0)
        I=[];J=[];Gs=[]
        for sh in (0,L):
            for i in range(L):
                j=(i+1)%L; fl=(1<<(i+sh))|(1<<(j+sh)); m=((s.R>>(i+sh))^(s.R>>(j+sh)))&1==1
                src=np.nonzero(m)[0]; t=np.searchsorted(S,s.R[src]^fl); I.append(s.ix[t]); J.append(src); Gs.append(gi[t])
        s.I,s.J,s.Gs=map(np.concatenate,(I,J,Gs))
        rf=lambda x:sum(((x>>i)&1)<<(L-1-i) for i in range(L)); t=np.searchsorted(S,rf(s.R&M)|(rf(s.R>>L)<<L)); s.rx,s.rg=s.ix[t],gi[t]
    def chars(s):
        for k in range(s.L):
            for w in ((1,-1) if len(s.sw)>1 else (1,)):
                for p in ((1,-1) if len(s.ph)>1 else (1,)): yield k,w,p
    def block(s,k,w,p):
        L=s.L; real=(2*k)%L==0
        ch=np.array([((-1.)**(2*k*r//L) if real else np.exp(2j*np.pi*k*r/L))*w**a*p**b for r,a,b in s.G]); N=(ch[:,None]*s.st).sum(0).real.round().astype(int); ok=N>0; new=np.cumsum(ok)-1
        m=ok[s.I]&ok[s.J]; I,J=s.I[m],s.J[m]; val=np.conj(ch[s.Gs[m]])*np.sqrt(N[I]/N[J]); n=int(ok.sum())
        H=sp.csr_matrix((val,(new[I],new[J])),shape=(n,n)); c1,c0=s.c1[ok].astype(float),s.c0[ok].astype(float)
        if real: return H,c1,c0
        a=np.arange(n); b_=new[s.rx[ok]]; z=np.conj(ch[s.rg[ok]]); q=b_==a; f=a<b_; h=2**-.5       # Theta |a> = z |b_>
        r=np.concatenate([a[q],a[f],b_[f],a[f],b_[f]]); c=np.concatenate([a[q],a[f],a[f],b_[f],b_[f]]); y=np.concatenate([np.exp(.5j*np.angle(z[q])),np.full(f.sum(),h+0j),h*z[f],np.full(f.sum(),1j*h),-1j*h*z[f]])
        w_=sp.csr_matrix((y,(r,c)),shape=(n,n)); H=(w_.conj().T@H@w_).tocsr()
        if H.nnz and abs(H.data.imag).max()>1e-13: raise RuntimeError('not real')
        return H.real.tocsr(),c1,c0
def classes(L,width=99):
    C={}
    for a in range(L+1):
        for b in range(L+1):
            if abs(a-L/2)<=width and abs(b-L/2)<=width: c=min((a,b),(b,a),(L-a,L-b),(L-b,L-a)); C[c]=C.get(c,0)+1
    return C
def blocks(L,width=99):          # yields (multiplicity, (a,b,k,w,p), T, c1, c0); momenta k and L-k have the same levels (reflection)
    for (a,b),m in classes(L,width).items():
        S=Sector(L,a,b)
        for k,w,p in S.chars():
            if k>L-k: continue
            T,c1,c0=S.block(k,w,p)
            if T.shape[0]: yield m*(1 if k in (0,L-k) else 2),(a,b,k,w,p),T,c1,c0

"""Second method, no creation operators: one layer = antisymmetric tensors, both layers = Kronecker product, full diagonalisation. Tests Theorem 1, the Remark and statement (c)."""
import numpy as np, itertools as it, resource, sys
from math import comb
rng=np.random.default_rng(7)
def sgn(p):
    s=1;p=list(p)
    for i in range(len(p)):
        for j in range(i): s*= -1 if p[j]>p[i] else 1
    return s
class Lay:                       # first quantisation: antisymmetric tensors, no creation operators
    def __init__(s,D,N):
        s.D,s.N=D,N; s.b=list(it.combinations(range(D),N)); s.B=len(s.b)
        J=np.zeros((D**N,s.B)); nf=1/np.sqrt(np.prod(np.arange(1,N+1)) if N else 1)
        for k,S in enumerate(s.b):
            for p in it.permutations(range(N)):
                i=0
                for a in p: i=i*D+S[a]
                J[i,k]=sgn(p)*nf
        s.J=J
    def one(s,A):
        if s.N==0: return np.zeros((1,1),complex)
        X=s.J.reshape(s.D,-1); return s.N*s.J.T@(A@X).reshape(-1,s.B)
    def two(s,A2):
        if s.N<2: return np.zeros((s.B,s.B),complex)
        X=s.J.reshape(s.D**2,-1); return s.N*(s.N-1)/2*s.J.T@(A2@X).reshape(-1,s.B)
_L={}
def L(D,N):
    if (D,N) not in _L: _L[D,N]=Lay(D,N)
    return _L[D,N]
def Tq(D,a,b):
    w=np.exp(2j*np.pi/D); X=np.roll(np.eye(D),1,axis=0); Z=np.diag(w**np.arange(D))
    return np.exp(1j*np.pi*a*b/D)*np.linalg.matrix_power(X,a%D)@np.linalg.matrix_power(Z,b%D)
def sph(D):                       # multipole operators from ladder operators
    s=(D-1)/2;m=np.arange(D)-s; Sp=np.diag(np.sqrt(s*(s+1)-m[:-1]*(m[:-1]+1)),-1); Sm=Sp.T; r=[]
    for l in range(1,D):
        O=np.linalg.matrix_power(Sp,l)
        for k in range(2*l+1):
            r.append((l,O/np.linalg.norm(O))); O=Sm@O-O@Sm
    return r
def ham(D,N,ops,v,w,U1,U2):
    a,b=L(D,N),L(D,D-N); V2=sum(x*np.kron(A,A.conj().T) for x,A in zip(v,ops)); V2=(V2+V2.conj().T)/2
    H=np.kron(a.two(V2)+a.one(U1),np.eye(b.B))+np.kron(np.eye(a.B),b.two(V2)+b.one(U2))
    for x,A in zip(w,ops):
        if x: H=H+x*np.kron(a.one(A),b.one(A.conj().T))
    return (H+H.conj().T)/2
def solve(D,N,H):
    e,u=np.linalg.eigh(H); a,b=L(D,N),L(D,D-N); ix={S:k for k,S in enumerate(b.b)}
    P=u[:,0].reshape(a.B,b.B); M=np.zeros((a.B,a.B),complex)
    for k,S in enumerate(a.b):
        C=tuple(x for x in range(D) if x not in S); M[:,k]=P[:,ix[C]]*sgn(S+C)
    t=np.trace(M); M=M*(abs(t)/t if abs(t)>1e-13 else 1)
    return e[1]-e[0], abs(t), np.linalg.eigvalsh((M+M.conj().T)/2)[0], np.linalg.norm(M-M.conj().T), e
her=lambda D,s:(lambda X:s*(X+X.conj().T)/2)(rng.normal(size=(D,D))+1j*rng.normal(size=(D,D)))
cl=lambda D:[(a,b) for a in range(D) for b in range(D) if (a,b)!=(0,0)]
def symw(D,f):
    r={}
    for a,b in cl(D): r.setdefault((a,b),f(a,b)); r.setdefault((-a%D,-b%D),r[a,b])
    return [r[c] for c in cl(D)]
bad=0
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform=='darwin' else 1024)
def ok(c,text):
    global bad; bad+=not c; print('ok    ' if c else 'FAILED',text,flush=True)
    if peak()>280: sys.exit('stopped: more than 280 MB')
def rep(n,rows):
    r=np.array(rows); print(n,'runs',len(r),'min gap %.2e min Tr M %.4f min eig M %.2e antiherm %.1e'%(r[:,0].min(),r[:,1].min(),r[:,2].min(),r[:,3].max()),flush=True); return r
# A torus: W only where needed plus random others, V any sign, U opposite
R=[]
for k in range(160):
    D=int(rng.integers(2,7));N=int(rng.integers(1,D)); ops=[Tq(D,*c) for c in cl(D)]; edge={(1,0),(D-1,0),(0,1),(0,D-1)}
    w=symw(D,lambda a,b:rng.random()+.05 if (a,b) in edge else (rng.random() if rng.random()<.3 else 0)); v=symw(D,lambda a,b:rng.normal())
    U=her(D,rng.choice([0,.3,1])); R.append(solve(D,N,ham(D,N,ops,v,w,U,-U))[:4])
r=rep('torus, random weights, many of them zero',R); ok(r[:,1].min()>1-1e-9 and r[:,2].min()>1e-9 and r[:,0].min()>1e-9,'torus: unique, M positive definite, bound holds in all runs')
R=[]
for k in range(100):
    D=int(rng.integers(2,7));N=int(rng.integers(1,D)); o=sph(D); wl=rng.random(D)+.05; vl=rng.normal(size=D); U=her(D,rng.choice([0,.3]))
    R.append(solve(D,N,ham(D,N,[A for l,A in o],[vl[l] for l,A in o],[wl[l] for l,A in o],U,-U))[:4])
r=rep('sphere, random weights',R); ok(r[:,1].min()>1-1e-9 and r[:,2].min()>1e-9 and r[:,0].min()>1e-9,'sphere: unique, M positive definite, bound holds in all runs')
# Coulomb on a torus of shape asp
def cw(D,d,asp,der=False,n=40):
    L1=np.sqrt(2*np.pi*D*asp);L2=2*np.pi*D/L1; w=np.zeros((D,D))
    for a in range(-n,n+1):
        for b in range(-n,n+1):
            q=np.hypot(2*np.pi*a/L1,2*np.pi*b/L2)
            if q>0: w[a%D,b%D]+=np.exp(-q*q/2-q*d)*(1 if der else 1/q)/D
    return w
cc=True
for D in (4,5):
    ops=[Tq(D,*c) for c in cl(D)]; Z=np.zeros((D,D))
    for N in range(1,D//2+1):
        o=[]
        for d in (0,.5,1,2,3,5):
            g=solve(D,N,ham(D,N,ops,[cw(D,0,1)[c] for c in cl(D)],[cw(D,d,1)[c] for c in cl(D)],Z,Z)); cc&=g[1]>=1-1e-9 and g[2]>0 and g[0]>1e-9; o.append('%.1e/%.3f'%(g[0],g[1]/comb(D,N)**.5))
        print('Coulomb, torus D',D,'N1',N,'gap/overlap at d=0,.5,1,2,3,5:',' '.join(o), 'bound %.3f'%comb(D,N)**-.5)
ok(cc,'Coulomb: unique, positive definite, bound holds')
z1=[];z2=[]
for D,N in ((4,1),(4,2),(6,1),(6,2),(6,3)):
    ops=[Tq(D,*c) for c in cl(D)]; w=cw(D,1,1); v=[cw(D,0,1)[c] for c in cl(D)]; Z=np.zeros((D,D))
    e=solve(D,N,ham(D,N,ops,v,[w[c] if sum(c)%2==0 else 0 for c in cl(D)],Z,Z)); f=solve(D,N,ham(D,N,ops,v,[w[c] if c[1]==0 else 0 for c in cl(D)],Z,Z))
    print('control, W only on a+b even: D',D,'N1',N,'spacing %.1e; W only on b=0: %.1e'%(e[0],f[0])); (z1 if N%2 else z2).append(e[0])
ok(max(z1)<1e-10,'Remark: with W only on a+b even every ground state for odd N1 is degenerate')
o=sph(4); e=solve(4,2,ham(4,2,[A for l,A in o],[0 for _ in o],[1.*(l%2) for l,A in o],np.zeros((4,4)),np.zeros((4,4)))); print('sphere D=4, N1=2, W_l only for odd l, V=0: spacing %.1e, but smallest eigenvalue of M %.1e: unique, not definite'%(e[0],e[2]))
c1=c2=0
for k in range(40):
    D,N=5,2; ops=[Tq(D,*c) for c in cl(D)]; v=[cw(D,0,1)[c] for c in cl(D)]; U=her(D,.3); w=[cw(D,2,1)[c] for c in cl(D)]; Z=np.zeros((D,D))
    c1+=solve(D,N,ham(D,N,ops,v,w,U,U))[1]<1; c2+=solve(D,N,ham(D,N,ops,v,[-x for x in w],U,-U))[1]<1
ok(c1>0 and c2>0,'controls that must fail: overlap below the bound in %d of 40 runs with equal potentials, %d of 40 with attraction'%(c1,c2))
lo=hi=9
# (h) derivative in d with and without the class of 0
for D,N in ((4,2),(5,2),(6,3)):
    o=[]
    for asp in (1,4,16,64):
        for d in (0,1,3):
            ops=[Tq(D,*c) for c in cl(D)]; w=cw(D,d,asp,n=90); v=cw(D,0,asp,n=90); g=cw(D,d,asp,True,90); Z=np.zeros((D,D)); H=ham(D,N,ops,[v[c] for c in cl(D)],[w[c] for c in cl(D)],Z,Z)
            u=np.linalg.eigh(H)[1][:,0]; G=ham(D,N,ops,[0]*len(ops),[-g[c] for c in cl(D)],Z,Z); x=(u.conj()@G@u).real; o.append('%+.1e(%+.1e)'%(x,x-g[0,0]*N*(D-N))); lo=min(lo,x); hi=min(hi,x-g[0,0]*N*(D-N))
    print('dE/dd without the class of 0 (with it), D',D,'shapes 1,4,16,64 x d 0,1,3:\n  ',' '.join(o))
ok(lo>0,'energy without the class of 0 rises with d; smallest slope %.1e, with that class %.1e'%(lo,hi))
# T>0 with tunnelling, Jordan-Wigner, N1 free, N1+N2=D
D=3;n=2*D; a=[]
for k in range(n):
    m=np.eye(1)
    for j in range(n): m=np.kron(m,np.array([[0,1],[0,0]]) if j==k else (np.diag([1,-1]) if j<k else np.eye(2)))
    a.append(m)
den=lambda A,l:sum(A[i,j]*a[i+l*D].T@a[j+l*D] for i in range(D) for j in range(D)); Nt=sum(x.T@x for x in a); I=np.where(abs(np.diag(Nt)-D)<1e-9)[0]; ops=[Tq(D,*c) for c in cl(D)]; W1=[den(A,0) for A in ops];W2=[den(A,1) for A in ops]
mx=-9;mc=-9
for k in range(300):
    w=symw(D,lambda x,y:rng.random()*rng.choice([0,1,3]));v=symw(D,lambda x,y:rng.normal()); U=her(D,rng.choice([0,1,3])); t=rng.choice([0,.3,2]); be=rng.choice([.3,1,5])
    for eq in (0,1):
        H=den(U,0)-(1-2*eq)*den(U,1)-t*sum(a[i].T@a[i+D]+a[i+D].T@a[i] for i in range(D))+rng.random()*(sum(x.T@x for x in a[:D])-D/2*np.eye(4**D))@(sum(x.T@x for x in a[:D])-D/2*np.eye(4**D))
        for x,y,A,B,C in zip(v,w,ops,W1,W2): H=H+x/2*(B@B.conj().T+C@C.conj().T-Nt)+y*B@C.conj().T
        e,u=np.linalg.eigh((H+H.conj().T)[np.ix_(I,I)]/2); p=np.exp(-be*(e-e[0]));p/=p.sum(); R=(u*p)@u.conj().T; ex=lambda X:np.trace(R@X[np.ix_(I,I)])
        s=max((ex(B@C.conj().T)-ex(B)*ex(C.conj().T)).real for B,C in zip(W1,W2))
        if eq: mc=max(mc,s)
        else: mx=max(mx,s)
ok(mx<1e-10 and mc>0,'statement (c) at T>0 with tunnelling, D=3: largest value %.1e with opposite potentials, %.1e with equal ones (control)'%(mx,mc))
print('peak %d MB'%peak()); print('ALL PASSED' if not bad else 'FAILED'); sys.exit(bool(bad))

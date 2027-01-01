# Twelve spins 1/2 with exchange couplings J_ij(t) >= 0 only: three groups of four carry one qubit each. A loop of couplings turns the two
# ground states, which time reversal exchanges, by opposite phases exp(+-i theta). Comparison with the three-qubit target at six sets of couplings.
import numpy as np, itertools
from common import *
import common
n=12; conf=[c for c in range(1<<n) if bin(c).count('1')==n//2]; ix={c:i for i,c in enumerate(conf)}; D=len(conf)
def ss(i,j):
    M=np.zeros(D); a=np.arange(D); b=a.copy()
    for k,c in enumerate(conf):
        if (c>>i&1)!=(c>>j&1): M[k]=-.25; b[k]=ix[c^(1<<i)^(1<<j)]
        else: M[k]=.25
    return M,b,(b!=a)
def add(H,x,B): M,b,f=B; a=np.arange(D); H[a,a]+=x*M; H[a[f],b[f]]+=.5*x
bond={(i,j):ss(i,j) for i in range(n) for j in range(i)}; B=lambda i,j:bond[max(i,j),min(i,j)]
K=np.zeros((D,D))
for t in range(3):
    for i,j in itertools.combinations(range(4*t,4*t+4),2): add(K,1.,B(i,j))
K[np.arange(D),np.arange(D)]+=4.5
ev=np.linalg.eigvalsh(K); check('groups alone: 8 states at 0, the rest >= 1',(abs(ev)<1e-9).sum()==8 and ev[8]>1-1e-9)
e=.5*np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],float); uv=np.array([[0,1],[np.sqrt(3)/2,-.5],[-np.sqrt(3)/2,-.5]]); C=4.
def coupling(M):
    g=np.sqrt(C-8/3*uv@M@uv.T); J=e.T@g@e; return J
pairs=[(0,1),(1,2),(2,0)]
def target(t):       # real 2x2 matrices M_ij in the basis (X,Z): r [cos a (XX+ZZ) + sin a (XZ-ZX)]
    out=[]
    for k in range(3):
        r=.5*(1+.55*np.cos(t+2*np.pi*k/3)); a=np.pi/6+.15*np.sin(t-2*np.pi*k/3); out.append(r*np.array([[np.cos(a),np.sin(a)],[-np.sin(a),np.cos(a)]]))
    return out
X=np.array([[0,1],[1,0.]]); Z=np.diag([1.,-1]); s=[X,Z]
def H3(t):
    H=np.zeros((8,8))
    for (i,j),M in zip(pairs,target(t)):
        for a in range(2):
            for b in range(2):
                f=[np.eye(2)]*3; f=list(f); f[i]=s[a]; f[j]=s[b]; H+=M[a,b]*np.kron(np.kron(f[0],f[1]),f[2])
    return H
def transport(H,N,q=2):
    F=F0=None; gap=9.; split=0.
    for t in np.linspace(0,2*np.pi,N+1):
        w,V=np.linalg.eigh(H(t)); gap=min(gap,w[q]-w[q-1]); split=max(split,w[q-1]-w[0]); V=V[:,:q]
        if F is None: F=F0=V
        else: U,_,T=np.linalg.svd(V.conj().T@F); F=V@(U@T)
    return F0.conj().T@F,gap,split
W,g3,s3=transport(H3,96); th0=abs(np.angle(np.linalg.eigvals(W))); fine=abs(np.angle(np.linalg.eigvals(transport(H3,2000)[0])))[0]
print('target: three qubits, phases +-%.5f in 96 steps (used below as well), %.5f in 2000 steps, gap %.3f, splitting %.1e'%(th0[0],fine,g3,s3))
check('target: opposite phases for the two ground states',abs(W.imag).max()<1e-12 and abs(th0[0]-th0[1])<1e-9 and .05<th0[0]<3)
Jmin=min(coupling(M).min() for t in np.linspace(0,2*np.pi,200) for M in target(t)); shift=max(0,.05-Jmin)
def links(t,lam,H):
    lo=9
    for (i,j),M in zip(pairs,target(t)):
        J=coupling(M)+shift; lo=min(lo,J.min())
        for a in range(4):
            for b in range(4): add(H,lam*J[a,b],B(4*i+a,4*j+b))
    return lo
def H12(lam,odd=0.):
    def h(t):
        H=K.copy(); lo=links(t,lam,H); h.lo=min(h.lo,lam*lo); return H
    h.lo=9; return h
errs=[]; ths=[]
for lam in (.2,.1,.05,.025,.0125,.00625):   # the difference changes its sign near 0.05; below that it falls, in the end like lambda (terms of third order, three links)
    h=H12(lam); R,g,sp=transport(h,96); th=abs(np.angle(np.linalg.eigvals(R))); errs.append(abs(th[0]-th0[0])); ths.append(th[0])
    print('12 spins, lambda %.5f: all J_ij >= %.5f, phases +-%.5f, gap/lambda^2 %.3f, splitting %.1e, difference from the target %+.5f'%(lam,h.lo,th[0],g/lam**2,sp,th[0]-th0[0])); check('  exchange only: the two phases are opposite, no splitting',abs(th[0]-th[1])<1e-7 and sp<1e-9 and h.lo>0)
ext=2*ths[-1]-ths[-2]; print('linear extrapolation from the two smallest lambda: %.5f'%ext); check('the phase tends to that of the target',errs[3]>errs[4]>errs[5] and abs(ext-th0[0])<5e-4,'errors '+' '.join('%.5f'%x for x in errs))
# control: a term that is odd under time reversal (b times the chirality of the first qubit in the target) lifts the pair and the phases are no longer opposite
Yy=np.array([[0,-1j],[1j,0]]); odd=.4*np.kron(np.kron(Yy,np.eye(2)),np.eye(2))
def H3o(t): return H3(t)+odd*(1+np.cos(t))
w=np.linalg.eigvalsh(H3o(0.)); check('control: an odd term splits the two ground states',w[1]-w[0]>.05,'splitting %.3f'%(w[1]-w[0]))
done()

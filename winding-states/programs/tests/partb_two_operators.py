# Equal sides, second set: Lemma 10.2 (W_1 <= D and its cost) with shuffled unequal blocks, built from Kronecker products; Lemma 10.6 (twist) on 900 fields.
import numpy as np, resource
from math import pi,sqrt
rng=np.random.default_rng(77)
def lap(L):
    return 2*np.eye(L)-np.roll(np.eye(L),1,0)-np.roll(np.eye(L),-1,0)
# Lemma 10.2, largest eigenvalue of D^{-1/2} W_1 D^{-1/2} and cost, unequal blocks; built from Kronecker products
for L,n,d in ((22,5,2),(26,4,2),(20,6,2),(10,3,3)):
    b=L//n; e=L-n*b; ln=np.array([b]*(n-e)+[b+1]*e); rng.shuffle(ln); own=np.repeat(np.arange(n),ln)
    A=np.zeros((n,L)); A[own,np.arange(L)]=1/ln[own]           # averages, one direction
    G=A-np.roll(A,-1,0)                                        # differences
    lam,Q=np.linalg.eigh(lap(L)); lam[0]=0
    M1=Q.T@(G.T@G)@Q; M0=Q.T@(A.T@A)@Q                          # in the eigenbasis of the Laplacian
    W=0; 
    for i in range(d):
        K=np.eye(1)
        for j in range(d): K=np.kron(K,M1 if j==i else M0)
        W=W+K
    W=W*b**(d-1)/(b+1)
    E=lam
    for j in range(d-1): E=np.add.outer(E,lam).ravel()
    E[0]=0; m=np.ones(L**d,bool); m[0]=False
    X=W[np.ix_(m,m)]/np.sqrt(np.outer(E[m],E[m])); top=np.linalg.eigvalsh(X)[-1]
    tr=(np.diag(W)[m]/np.sqrt(E[m])).sum(); S=np.diag(E)-W
    C=np.sqrt(E).sum()-np.sqrt(np.clip(np.linalg.eigvalsh(S),0,None)).sum()
    print('blocks (L,n,d)=%s: largest eigenvalue of W_1 relative to D %.4f (<=1), |W const| %.1e, C(W_1) %.3f <= trace %.3f <= %.3f'%((L,n,d),top,abs(W[0]).max(),C,tr,2**.5*d*n**d/b))
    assert top<=1+1e-9 and C<=tr+1e-9<=2**.5*d*n**d/b+1e-8
# Lemma 5, worst case over all disc-valued averages is replaced by hostile angles: gradient ascent on the change is not needed, random and ordered angles
w=0
for L,n in ((90,9),(97,12),(64,16)):
    b=L//n; e=L-n*b; ln=np.array([b]*(n-e)+[b+1]*e); own=np.repeat(np.arange(n),ln); A=np.zeros((n,L)); A[own,np.arange(L)]=1/ln[own]
    x=np.arange(L)
    for t in range(300):
        k=rng.integers(-2,3,2); 
        if not k.any(): continue
        amp=rng.uniform(0,3.2); th=amp*rng.uniform(-1,1,(L,L))+rng.uniform(0,3)*rng.uniform(-1,1,(n,n))[np.ix_(own,own)]+2*pi*rng.integers(-2,3)*x[:,None]/L
        tw=2*pi*(k[0]*x[:,None]+k[1]*x[None])/L; y=[]
        for q in (th,th+tw):
            a=A@np.exp(1j*q)@A.T; g=rng.uniform(0,1) if not y else g; a1=.8
            y.append(sqrt((abs(a-np.roll(a,1,0))**2).sum()+(abs(a-np.roll(a,1,1))**2).sum()+g*(np.clip(a1-abs(a)**2,0,None)**2).sum()))
        w=max(w,abs(y[1]-y[0])/sqrt(k@k))
print('twist: largest |change of sqrt Y|/|k| in 900 trials %.2f (bound 38; uniform twist from rest gives 2 pi=6.28)'%w)
print('RESULT','PASS' if w<=38 else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

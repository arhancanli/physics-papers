# Condition (H3) of version 2: the joint state of past light R, store S and inputs I only has to commute with the charge of I. FLOATING POINT.
# Everything is written in the whole space R x S x I at the cut. I has a charge m and an inner state (2 values), so past, store and inputs may be entangled inside one charge m.
# For a given device the law for ALL states of one input charge is  A^+B + B^+A <= c (A^+A + B^+B + 1)  on that charge; we print the largest ratio of the two sides, divided by c = cos(pi/(n+2)).
import numpy as np, scipy.linalg as sl, resource
rng=np.random.default_rng(20270103); ok=True
c=lambda n:np.cos(np.pi/(n+2))
def unitary(d):
    x=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); q,r=np.linalg.qr(x); return q*(np.diag(r)/abs(np.diag(r)))
def basis(n,L): return [(k,m,i) for k in range(n+1) for m in range(L+1) for i in range(2)]
def later(n,L,kind,m0=0,e=0.):        # B on S x I, followed back to the cut; the unitary conserves k+m
    X=basis(n,L); D=len(X); pos={x:j for j,x in enumerate(X)}; U=np.zeros((D,D),complex)
    for t in range(n+L+1):
        J=[j for j,x in enumerate(X) if x[0]+x[1]==t]
        if kind=="random": W=unitary(len(J))
        else:                         # |k>|m0> -> |0>|m0+k>, with a turn of the inner state that depends on k, and a disturbance e
            W=np.zeros((len(J),len(J)),complex); V={k:unitary(2) for k in range(n+1)}
            for a,j in enumerate(J):
                k,m,i=X[j]; y=(0,m0+k) if m==m0 else ((m-m0,m0) if k==0 and m0<m<=m0+n else (k,m))
                for i2 in range(2): W[J.index(pos[(y[0],y[1],i2)]),a]=V[k if m==m0 else 0][i2,i]
            W=np.linalg.qr(W+e*unitary(len(J)))[0]
        U[np.ix_(J,J)]=W
    low=np.zeros((D,D))
    for j,(k,m,i) in enumerate(X):
        if m>0: low[pos[(k,m-1,i)],j]=np.sqrt(m)
    return X,U.conj().T@low@U
def ratio(n,X,B,LA,charge=None):      # largest (A^+B+B^+A)/(A^+A+B^+B+1); charge=None: all states, also those with coherence between input charges
    J=[j for j,x in enumerate(X) if charge is None or x[1]==charge]
    b=B[np.ix_(J,J)]; E=(B.conj().T@B)[np.ix_(J,J)]; A=np.diag(np.sqrt(np.arange(1,LA+1.)),1); q=len(J)
    H=np.kron(A.T,b); H=H+H.conj().T; W=np.kron(np.diag(np.arange(LA+1)+1.),np.eye(q))+np.kron(np.eye(LA+1),E)
    d=len(H); return sl.eigh(H,W,eigvals_only=True,subset_by_index=[d-1,d-1])[0]
print("1. states that commute with the charge of the inputs, correlated or entangled with them inside one charge: the law holds")
cnt=viol=0
for n in (1,2,3):
    w=0
    for t in range(12):
        X,B=later(n,9,"random")
        for m in range(0,8): r=ratio(n,X,B,9,m)/c(n); w=max(w,r); cnt+=1; viol+=r>1+1e-10
    print("   n=%d, random devices: largest ratio/c %.4f"%(n,w)); w=0
    for m0 in (0,1,4):
        for e in (0.,.03,.3):
            X,B=later(n,9,"device",m0,e)
            for m in range(0,8): r=ratio(n,X,B,m0+n+4,m)/c(n); w=max(w,r); cnt+=1; viol+=r>1+1e-10
    print("   n=%d, device of Theorem 2 with inner states, also disturbed: largest ratio/c %.6f"%(n,w)); ok&=w>.9
print("   cases %d, violations %d"%(cnt,viol)); ok&=viol==0
print("2. Lemma 1 on random vectors with one input charge: sum of beta_k = N_B, only the steps k -> k-1 carry coherence")
def lemma(n,mixed):
    X,B=later(n,6,"random"); LA=6; A=np.kron(np.diag(np.sqrt(np.arange(1,LA+1.)),1),np.eye(len(X))); BB=np.kron(np.eye(LA+1),B)
    K=np.tile([x[0] for x in X],LA+1); M=np.tile([x[1] for x in X],LA+1)
    p=(rng.normal(size=len(K))+1j*rng.normal(size=len(K)))*(1. if mixed else M==3); p/=np.linalg.norm(p)
    P=[(K==k)*1. for k in range(n+1)]; y=[BB@(P[k]*p) for k in range(n+1)]; a=A@p
    return max(abs(sum(np.linalg.norm(v)**2 for v in y)-np.linalg.norm(BB@p)**2),abs(np.vdot(a,BB@p)-sum(np.vdot(P[k-1]*a,y[k]) for k in range(1,n+1))))
d=max(lemma(n,False) for n in (1,2,3) for _ in range(5)); ok&=d<1e-10; print("   largest error %.1e"%d)
print("3. CONTROLS that must fail")
d=min(lemma(n,True) for n in (1,2,3) for _ in range(5)); ok&=d>1e-3
print("   a) Lemma 1 for vectors with coherence between input charges: smallest error %.3f -> %s"%(d,"VIOLATED as it must" if d>1e-3 else "FAIL"))
for n in (1,2):
    X,B=later(n,9,"device",4); r=ratio(n,X,B,9)/c(n); ok&=r>1
    print("   b) n=%d, all states, also coherence between input charges (a common phase of past and input): ratio/c %.4f -> %s"%(n,r,"VIOLATED as it must" if r>1 else "FAIL"))
print("ALL OK" if ok else "FAIL")
print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

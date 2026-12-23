# tests_finite.py: inequality (5.5) of the paper as an operator inequality on small systems, random fields and random real t_j; control without the noise term.
import numpy as np
rng=np.random.default_rng(1); w=9; w2=9
for n,B in ((4,[(0,1),(1,2),(2,3),(3,0)]),(6,[(i,(i+1)%6) for i in range(6)]),(4,[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)])):
    sm=np.array([[0,0],[1.,0]]); Sm=[np.kron(np.kron(np.eye(2**i),sm),np.eye(2**(n-1-i))) for i in range(n)]
    def H(A): K=sum(np.exp(1j*a)*Sm[x].T@Sm[y] for (x,y),a in zip(B,A)); return -(K+K.conj().T)
    E0=np.linalg.eigvalsh(H(np.zeros(len(B))))[0]
    for t in range(200):
        A=rng.uniform(-1,1,len(B))*rng.choice([0,.2,3]); Dm=np.zeros((len(B),n),complex)
        for b,(x,y) in enumerate(B): Dm[b,x]+=1; Dm[b,y]-=np.exp(1j*A[b])
        l,u=np.linalg.eigh(Dm.conj().T@Dm); b2=rng.uniform(.02,.5); a2=1-b2; tj=rng.uniform(0,1.2,n); I=np.eye(2**n); R=0; R0=0
        for j in range(n):
            d=sum(np.conj(u[x,j])*Sm[x] for x in range(n)); N=(d.conj().T@d+d@d.conj().T)/2
            R=R+l[j]*(2*tj[j]*(a2*N+b2/2*I)-tj[j]**2*(N-I/2+I/(4*a2*b2))); R0=R0+l[j]*(2*tj[j]*(a2*N+b2/2*I)-tj[j]**2*(N-I/2))
        w=min(w,np.linalg.eigvalsh(a2**2*H(A)-E0*I-R)[0]); w2=min(w2,np.linalg.eigvalsh(a2**2*H(A)-E0*I-R0)[0])
print('finite measurement inequality, smallest eigenvalue',w,'control without the noise term',w2)
assert w>-1e-9 and w2<0; print('RESULT tests_finite done')

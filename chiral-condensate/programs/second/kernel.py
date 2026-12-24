# Lemma 3.2 on the full 2^{2N}-dimensional site algebra, Grassmann multiplication with signs; smallest eigenvalue as a function of c; control c = 1.05/N
import numpy as np
from math import factorial
ok=True
for N in (1,2,3,4):
    n=2*N; dim=1<<n; R=np.zeros((dim,dim)) # generators 2a=psibar_a, 2a+1=psi_a, v_I increasing order
    for I in range(dim):
        for a in range(N):
            if I>>(2*a)&3==0:
                sg=(-1)**(2*bin(I&((1<<(2*a))-1)).count("1")); R[I|(3<<(2*a)),I]+=sg   # psibar_a psi_a v_I, moved past the lower generators
    def low(c): return min(np.linalg.eigvalsh(sum((-c)**k/factorial(k)*np.linalg.matrix_power(R,k)@np.linalg.matrix_power(R,k).T for k in range(N+1))))
    cs=np.linspace(0,1/N,41); print("N",N,"min eigenvalue on [0,1/N]: %.6f at c=1/N: %.6f ; control c=1.05/N: %.4f"%(min(low(c) for c in cs),low(1/N),low(1.05/N)))
    ok&=min(low(c) for c in cs)>-1e-12 and low(1.05/N)<-0.01
print("RESULT kernel",("PASS" if ok else "FAIL"))

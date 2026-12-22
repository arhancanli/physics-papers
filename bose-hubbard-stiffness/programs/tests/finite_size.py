# Remark 4.1: size of the finite-volume bound at one particle per site, computed from gamma_0/N>s and the infrared bound alone:
# x=2 gamma_q+1 is at most the root of x^2=(1/(s eps))(eps+mu1+(x+1)h/2), mu1=2U, h=mu1/(sV).  Floating point, not a proof.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
for d,U,s in ((3,9.,.26),(3,1.,.90),(2,3.35,.30),(2,1.,.80)):
    r=[]
    for L in ((3,4,6,8,12,24,48,96) if d==3 else (3,4,8,16,64,256,1024,2048)):
        c=2-2*np.cos(2*np.pi*np.arange(L)/L); e=c
        for _ in range(d-1): e=np.add.outer(e,c)
        e=e.ravel()[1:]; V=L**d; mu=2*U; h=mu/(s*V); B=h/(2*s*e); C=(1+mu/e)/s+B; x=(B+np.sqrt(B*B+4*C))/2
        k=(((x-1)/2)**2).sum()/V; t=(k*L/V)**.5; r.append('%d:%.4f'%(L,max(0,s-t)**4/(2*(s*s+(k+1)/V))))
    print('d=%d U=%g s=%.2f limit %.4f | L:bound'%(d,U,s,s*s/2),' '.join(r))

print('RESULT finite_size four lines printed')

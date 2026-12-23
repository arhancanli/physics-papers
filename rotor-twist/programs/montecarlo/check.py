# exact Trotter product for a ring of 3 rotors: <W^2>, <N^2>, S, to test worm.c  (same splitting, full space, cut 4)
import numpy as np, itertools, sys, os, subprocess, tempfile, shutil
from scipy.special import iv
L,M,b,r,cut=3,6,1.5,2.0,4; e=b/M; n=np.array(list(itertools.product(range(-cut,cut+1),repeat=L))); ix={tuple(a):i for i,a in enumerate(n)}
D=np.exp(-e*r*(n**2).sum(1)); 
def T(p):
    X=np.eye(len(n),dtype=complex)
    for x in range(L):
        y=(x+1)%L; B=np.zeros_like(X)
        for j in range(-6,7):
            for i,a in enumerate(n):
                c=a.copy(); c[x]-=j; c[y]+=j; q=ix.get(tuple(c))
                if q is not None: B[q,i]+=iv(j,e)*np.exp(1j*p*j*(y==0))
        X=B@X
    return X*D[None,:]
h=.02; Z=[np.trace(np.linalg.matrix_power(T(p),M)).real for p in (0,h)]; P=np.linalg.matrix_power(T(0),M).real; N=n.sum(1)
x2,n2=2*(1-Z[1]/Z[0])/h**2,(np.diag(P)*N**2).sum()/np.trace(P); print('exact W2 %.5f N2 %.5f'%(2*(1-Z[1]/Z[0])/h**2,(np.diag(P)*N**2).sum()/np.trace(P)))
cc=shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
if not cc: print('FAILED no C compiler'); sys.exit(1)
t=tempfile.mkdtemp(); b=os.path.join(t,'worm'); subprocess.run([cc,'-O3','-o',b,os.path.join(os.path.dirname(os.path.abspath(__file__)),'worm.c'),'-lm'],check=True)
o=subprocess.run([b,'1','3','6','1.5','2.0','200000000','1000'],capture_output=True,text=True).stdout.split(); shutil.rmtree(t)
w,dw,q,dq=float(o[o.index('W2')+1]),float(o[o.index('W2')+2]),float(o[o.index('N2')+1]),float(o[o.index('N2')+2])
print('worm  W2 %.5f +- %.5f  N2 %.5f +- %.5f'%(w,dw,q,dq)); ok=abs(w-x2)<5*dw and abs(q-n2)<5*dq and dw<.01*x2
print('RESULT Monte Carlo agrees with the exact ring' if ok else 'FAILED'); sys.exit(0 if ok else 1)

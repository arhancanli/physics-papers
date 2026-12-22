# Section 5.2: the energies u_p, v_p >= 0 at twist theta and the formula for u_p+v_p, for both ends of the interval of mu.
# control: the sign of the excess energy DE in the definition of u_p reversed.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from box import Box, finish
from finite_twist import Hth, low, dist
import scipy.sparse as sp
def cr(B,C,x):   # a_x^* : N -> N+1
    S=B.S.astype(np.int64).copy(); v=np.sqrt(S[:,x]+1.); S[:,x]+=1; i=C.o[np.searchsorted(C.h,S@C.key)]; return sp.csr_matrix((v,(i,np.arange(B.D))),(C.D,B.D))
bad=n=0; mn=9.; es=0.; loose=0
for dims,N,U in [((3,),3,4.),((5,),4,8.),((3,3),3,3.35),((3,3),5,1.),((3,3),4,40.),((4,4),3,9.),((3,3,3),3,9.)]:
    B,C,A=Box(dims,N),Box(dims,N+1),Box(dims,N-1); V=B.V; L=dims[0]; rho=N/V; d=len(dims)
    E=[low(Hth(b,U,0.))[0][0] for b in (A,B,C)]
    for th in (.3,1.,2.5):
        t=th/L; w,v=low(Hth(B,U,th)); 
        if w[1]-w[0]<1e-7: continue
        v=v[:,0]; DE=w[0]-E[1]; a,q=dist(B,v); HC=Hth(C,U,th); HA=Hth(A,U,th); up=[cr(B,C,x)@v for x in range(V)]; dn=[cr(A,B,x).conj().T@v for x in range(V)]
        for i,p in enumerate(q):
            f=np.exp(1j*(B.xs@p))/V**.5; P=sum(f[x]*up[x] for x in range(V)); M=sum(np.conj(f[x])*dn[x] for x in range(V))
            yp=np.vdot(P,HC@P).real-w[0]*np.vdot(P,P).real; ym=np.vdot(M,HA@M).real-w[0]*np.vdot(M,M).real
            assert abs(np.vdot(P,P).real-a[i]-1)<1e-8 and abs(np.vdot(M,M).real-a[i])<1e-8
            for mu in (E[1]-E[0],E[2]-E[1]):
                u=yp-(mu-DE)*(a[i]+1); vv=ym+(mu+DE)*a[i]; s=2*U*rho-2*np.cos(p-t*(np.arange(d)==0)).sum()-mu+DE*(2*a[i]+1)
                n+=1; mn=min(mn,u,vv); es=max(es,abs(u+vv-s)); bad+=u<-1e-8 or vv<-1e-8; loose+=(yp-(mu+DE)*(a[i]+1)<-1e-8)
if 'control' in sys.argv[1:]: finish('',0,'with the wrong sign u_p is negative in %d of %d cases'%(loose,n),loose>0)
finish('energies_twist',bad==0,'%d cases, violations %d, least value of u_p, v_p %.4f, error of the sum formula %.1e'%(n,bad,mn,es))

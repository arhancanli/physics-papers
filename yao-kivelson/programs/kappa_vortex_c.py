"""Program C: certified energy of the honeycomb vortex pattern (side 3) for |kappa|<=k: 9(e_k(vortex)-e_k(0)) >= 9( -(1/4) avg Tr (h0^2+144k^2)^(1/2) - e_0 ), chord bound."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, math; from common_c import *
T=Torus(9,3,3); chi=np.ones((27,2)); vv=np.array([-1 if fold((3*p[0],3*p[1]))==(3,3) else 1 for p in T.cells]); sb=T.gauge(chi,vv); assert (T.flux(chi,sb)==vv).all() and (vv<0).sum()==6; H=T.honey(sb,0.)
n1=sum(np.count_nonzero(np.triu(B+B.conj().T)) for (m,n),B in H.items() if m==1); n2=sum(np.count_nonzero(np.triu(B+B.conj().T)) for (m,n),B in H.items() if n==1)
N=6000; d=2*math.pi/N; t=(np.arange(N)+.5)*d; s=0.
for a in range(0,N,500): s+=np.abs(1+np.exp(1j*t[a:a+500,None])+np.exp(1j*t)).sum()
mf=s/N**2; e0=-mf/2; e0u=-(mf-(2*(1-math.sin(d/2)/(d/2))))/2; print("e_0 = %.9f, upper bound %.9f"%(e0,e0u))
N1,N2=120,160; t1=(np.arange(N1)+.5)*2*math.pi/N1; t2=((np.arange(N2)+.5)*2*math.pi/N2)[:N2//2]; ev=np.concatenate([np.linalg.eigvalsh(bloch(H,t1,y)) for y in t2])
pen=4*(n1*(math.tan(math.pi/N1)/(math.pi/N1)-1)+n2*(math.tan(math.pi/N2)/(math.pi/N2)-1))
for k in (0,5e-4,1e-3,1.4e-3,2e-3):
    v=np.sqrt(ev**2+144*k*k).sum(1).mean(); lo=9*(-(v+pen)/4/54-e0u); print("RESULT kappa<=%.4g: 9(e(vortex)-e(0)) >= %.5f  (value %.5f)"%(k,lo,9*(-v/4/54-e0)))

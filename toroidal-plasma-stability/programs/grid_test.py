# Floating point: the decisive inequality on a grid, by a second derivation: V is taken from the paper as a formula, everything else (J, curl V, lam, C) is computed
# from the vector fields with complex-step derivatives (exact to rounding), not from the hand-written C of cert1/cert2.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, resource, warnings; warnings.filterwarnings("ignore")
from equilibrium import Eq
H=1e-30
def V(e,R,Z):
    r=R*R; z=Z*Z; x=r-1; u=1/e.F2; L=np.log(r)/x; Ux=e.k2/4*x+e.d*(r*L-1); U=x*Ux; w=e.al*r+1-e.al; psi=w*z+U; M=e.A+e.P; Y=e.k2/2+e.d*L
    ph=np.sqrt(1-2*e.A*psi*u); pU=np.sqrt(1-2*e.A*U*u); m0=(e.P+2*e.A*M*u*Ux/(1+pU))/(2*r*Y); m1=sum(c*x**i*z**k for i,k,c in e.mono); h1=e.al*z+x*Y
    b=M*e.A*u/(pU+ph)-(r/w)*(e.al*m0+h1*m1); return np.array([Z*b/R,(M/e.F0-e.A/(e.F0*ph))/R,-(m0+z*m1)]),psi
def B(e,R,Z):
    r=R*R; x=r-1; L=np.log(r)/x; w=e.al*r+1-e.al; psi=w*Z*Z+x*(e.k2/4*x+e.d*(r*L-1)); pR=2*R*(e.al*Z*Z+x*(e.k2/2+e.d*L)); pZ=2*w*Z
    return np.array([pZ/R,np.sqrt(e.F2-2*e.A*psi)/R,-pR/R]),np.array([pR,0*pR,pZ])
def curl(fun,e,R,Z):
    f=fun(e,R,Z)[0].real; dR=fun(e,R+1j*H,Z)[0].imag/H; dZ=fun(e,R,Z+1j*H)[0].imag/H
    return np.array([-dZ[1],dZ[0]-dR[2],dR[1]+f[1]/R]),dR,dZ
def allC(e,nr=260,nz=130):
    r=np.linspace(e.rl,e.rh,nr+1)[:-1]+0.3713*(e.rh-e.rl)/nr; Zs=np.linspace(0,1,nz)*e.ZB; R,Z=[a.ravel() for a in np.meshgrid(np.sqrt(r),Zs,indexing='ij')]
    R=R+0j; Z=Z+0j; v,psi=V(e,R,Z); k=psi.real<=e.pb; R,Z=R[k],Z[k]; v,psi=V(e,R,Z); v=v.real; b,gp=B(e,R,Z); b=b.real; gp=gp.real
    cB,_,_=curl(B,e,R,Z); cV,_,_=curl(V,e,R,Z); mu=(e.A+e.P)/e.F0; Rr=R.real
    jxb=np.cross(cB,b,axis=0); e0=abs(jxb+e.P*gp).max(); e1=abs(cB-mu*b-np.cross(gp,v,axis=0)).max(); e2=abs((v*b).sum(0)-e.P).max()
    cxb=np.cross(cV,b,axis=0); lam=(cxb*gp).sum(0)/(gp**2).sum(0); e3=(np.sqrt(((cxb-lam*gp)**2).sum(0))).max()
    eta=1-2*e.ZB*mu/np.pi; C=lam-(v[0]**2+v[1]**2)/eta-v[2]**2; i=C.argmin(); return C,(Rr[i],Z.real[i],psi.real[i]),(e0,e1,e2,e3),eta,Z.real.max(),len(C)
if __name__=="__main__":
    for n in 'ABC':
        e=Eq(n); C,at,er,eta,zm,N=allC(e)
        print('%s F0^2=%.1f q0=%.4f points %d  force balance J x B-grad p %.0e, J-mu B-grad psi x V %.0e, V.B-P %.0e, curlV x B-lam grad psi %.0e; eta %.4f; Zmax %.4f < %.4f; min C %.4f at R,Z,psi=%.3f,%.3f,%.3f'%((n,e.F2,e.q0,N)+er+(eta,zm,e.ZB,C.min())+at))
        lo=[]
        for u in np.linspace(1e-6,1,21): ee=Eq(n,F2=e.F2min/u); lo.append(allC(ee,240,120)[0].min())
        print('   min C over 21 values of 1/F0^2 from 0 to the end: smallest %.4f, largest %.4f'%(min(lo),max(lo)))
        a,b=e.F2min*0.4,e.F2min      # where the criterion (this V) loses positivity
        for _ in range(22):
            m=(a+b)/2; ee=Eq(n,F2=m); ok=(1-2*e.ZB*(e.A+e.P)/np.sqrt(m)/np.pi)>0 and allC(ee,200,100)[0].min()>0
            a,b=(a,m) if ok else (m,b)
        print('   criterion with this V: C>0 down to F0^2=%.2f, q0=%.4f'%(b,Eq(n,F2=b).q0))
    print('RESULT grid_test done, rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)

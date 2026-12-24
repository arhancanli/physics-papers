# Floating point: shape, beta, q and current profile by a separate quadrature
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from equilibrium import Eq
from modes_test import theta_map
x,w=np.polynomial.legendre.leggauss(200); trap=lambda f,x:((f[1:]+f[:-1])/2*np.diff(x)).sum()
for n in 'ABC':
    e=Eq(n); a=np.sqrt(e.pb); r1,r2=e.r_of_sigma(np.array([-a,a]))[0]; Ri,Ro=np.sqrt([r1,r2]); Rg,am=(Ri+Ro)/2,(Ro-Ri)/2
    t=np.linspace(0,2*np.pi,40001); R,Z,*_=e.surf(1.0,t); i=Z.argmax()
    # volume average of p over R dR dZ in (s,t): |d(R,Z)/d(s,t)|
    S=(x+1)/2; num=den=I=0
    for s,ws in zip(S,w/2):
        tt=np.linspace(0,2*np.pi,401)[:-1]; R1,Z1,Rs,Rt,Zs,Zt=e.surf(s,tt); J=abs(Rs*Zt-Rt*Zs)*2*np.pi/400*ws; num+=(J*R1).sum()*e.P*e.pb*(1-s*s); den+=(J*R1).sum(); I+=(J*(e.P*R1+e.A/R1)).sum()
    pa=num/den; B0=e.F0/Rg; Bv=e.F(e.pb)/Rg; Ln=trap(np.hypot(np.diff(R,append=R[1]),np.diff(Z,append=Z[1])),np.arange(len(t))) ; pR,pZ=e.dpsi(R,Z); Bp=np.hypot(pR,pZ)/R; Bpa=I/Ln
    print(n,'R_g/a %.3f elong %.3f triang %.3f | q0 %.4f q95 %.3f qedge %.3f | beta %.4f (vac %.4f) | beta_N %.2f | beta_pol 2<p>/<Bp>^2 %.2f | current density axis/edge out %.2f/%.2f in %.2f'%(Rg/am,Z.max()/am,(Rg-R[i])/am,e.q0,theta_map(e,np.sqrt(.95))[1],theta_map(e,1.)[1],2*pa/B0**2,2*pa/Bv**2,100*2*pa/B0**2*am*B0/(I/(.4*np.pi)),2*pa/Bpa**2,e.P+e.A,e.P*Ro+e.A/Ro,e.P*Ri+e.A/Ri))
    # parallel current sigma=J.B/B^2=A/F+P F/B^2 : pointwise range over the plasma, and <J.B>/<B^2> at the edge, both over the axis value mu_*
    f=lambda S,t:(lambda R,Z:(e.A/e.F(e.pb*S*S)+e.P*e.F(e.pb*S*S)/sum(b*b for b in e.B(R,Z)),sum(b*b for b in e.B(R,Z)),R,Z))(*e.surf(S,t)[:2])
    tt=np.linspace(0,2*np.pi,721)[:-1]; mu=(e.A+e.P)/e.F0; sg=np.array([f(S,tt)[0] for S in np.linspace(.01,1,50)])/mu; R1,Z1,Rs,Rt,Zs,Zt=e.surf(1.0,tt); w1=abs(Rs*Zt-Rt*Zs)*R1; B2=f(1.0,tt)[1]; av=(w1*B2).sum()/w1.sum()
    print('   sigma/sigma_axis over the plasma %.3f to %.3f ; <J.B>/<B^2> edge over axis %.3f'%(sg.min(),sg.max(),(e.A/e.F(e.pb)+e.P*e.F(e.pb)/av)/mu))
print('RESULT profile_test done')

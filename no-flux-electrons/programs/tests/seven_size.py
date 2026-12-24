# (i) smaller lambda with the parameters and the zeta of lambda_1; (ii) the lambda with the largest proved field; (iii) units, and the size of L below which the
# quantisation of flux alone excludes flux.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import seven_sum as m
from math import *
from scipy.optimize import minimize
T=m.loadT('blockII.json')
for l1,c1,s,th in((1e-4,.0473,.1355,.055),(5e-5,.0476,.138,.105),(2e-5,.0476,.138,.115)):
    m.budget(T,l1,c1,s,th); e=m.CACHE[id(T),l1][4]; z=T['z0']/(1+e); print('(i) lam_1 %.0e:'%l1,['%.3g: %.5e'%(l1*f,m.budget(T,l1*f,c1,s,th,zeta=z)) for f in(1,.9,.7,.4,.1,.01)])
r=[]
for lam in(5e-5,6e-5,7e-5,8e-5,9e-5,1e-4,1.1e-4):
    o=minimize(lambda p:-1e3*m.budget(T,lam,p[0]/100,p[1]/10,p[2]/10) if .01<p[2]<5 else 9,(4.74,1.36,.7),method='Nelder-Mead',options=dict(maxiter=70)); r.append((lam,-o.fun/1e3,-o.fun/1e3*lam**2*1e8/1e-0))
print('(ii) lam, a, a*(lam/1e-4)^2:',['%.1e %.3e %.3e'%x for x in r])
e_,hb,mu0,a0=1.602176634e-19,1.054571817e-34,1.25663706e-6,.4e-9
unit=hb/(2*e_*a0**2); ig2=hb**2/(4*e_**2*mu0*a0)/e_; print('(iii) unit of field %.1f T, 1/g^2 = %.1f eV'%(unit,ig2))
for lam,a in((1e-4,3.4e-4),(5e-5,1.19e-3)):
    K=lam**2*32.795/2; g2K=K/ig2; H=.99/(pi/(a*g2K)+1/pi); Lc=sqrt(2*pi/H); print('   lam %.0e eV, U=1 eV: K=%.3e eV g^2K=%.3e H_0=%.3e units = %.3e T; field of the earth 5e-5 T is %.1e times larger; trivial bound 2pi/L^2 exceeds H_0 up to L=%.2e (%.1f mm); flux through the cross-section at L=1e5: %.1e h/2e; M needed for aM>1/2: %.0f'%(lam,K,g2K,H,H*unit,5e-5/(H*unit),Lc,Lc*a0*1e3,H*1e10/2/pi,.5/a))
print('RESULT seven_size done')

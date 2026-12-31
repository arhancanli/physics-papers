# The figure of the paper: OUT/curve.pdf. Two cylinders and the sphere: level 0 is exact; two crossed velocities: 30 levels, a lower bound for H_c2.
import sys, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from curve import h, Ga, C7
from models_core import F
from data_core import D
from scipy.optimize import brentq
t=np.linspace(.02,.995,60); H0=np.array([h(x) for x in t]); f,a=plt.subplots(1,2,figsize=(9.6,3.9)); A=a[0]
A.plot(np.r_[0,t,1],np.r_[h(0),H0,0],'k',lw=2.2,label='universal curve'); A.fill_between(np.r_[0,t,1],0,np.r_[h(0),H0,0],color='.88')
c,q=np.polynomial.legendre.leggauss(40); sph=lambda x:sum(b*.5*Ga(1.5*x*(1-z*z)) for z,b in zip(c,q)); two=lambda x:.5*(Ga(x*1.8)+Ga(x*.2))
for W,l,s in ((sph,'sphere','C0-'),(two,'two cylinders, speeds 1:3','C1-')): A.plot(t,[C7*x*x*np.exp(brentq(lambda y:W(np.exp(y))+np.log(x),-14,30)) for x in t],s,lw=1.2,label=l)
xs=np.geomspace(.004,25,22); v=np.array([[1.,0.],[0.,1.]]); y=np.array([F(x,v,np.ones(2)/2,np.ones((1,2)),np.zeros(1)) for x in xs]); T=np.exp(-y); m=T>.12; A.plot(T[m],(C7*.5*xs*T*T)[m],'C2-',lw=1.2,label='two crossed velocities'); print('crossed velocities, lowest T/T_c %.3f, ratio at least %.3f'%(T[-1],C7*.5*xs[-1]*T[-1]**2))
def pt(n): return np.array(sorted(D[n])).T
x,y=pt('Nb, average over directions'); A.plot(x,y,'o',mfc='w',color='C0',ms=4,label='Nb')
for n,s,l,k in (('KFe2As2, along c',.71*2.79,'KFe$_2$As$_2$, along c','s'),('KFe2As2, in the plane',3.8*2.79,'KFe$_2$As$_2$, in the plane','v')): x,y=pt(n); A.plot(x,y/s,k,color='C3',mfc='w' if k=='s' else 'C3',ms=4,label=l)
A.set(xlim=(0,1),ylim=(0,1.15),xlabel='$T/T_c$',ylabel='$H_{c2}(T)\\,/\\,(T_c|H_{c2}\\prime|)$'); A.legend(fontsize=7.5,loc='upper right',framealpha=.9); B=a[1]
for n,k,c in (('MgB2, in the plane','o','C4'),('MgB2, along c','s','C4'),('NbSe2 (1), in the plane','o','C5'),('NbSe2 (1), along c','s','C5'),('Nb, average over directions','o','C0'),('KFe2As2, in the plane','v','C3'),('KFe2As2, along c','s','C3')):
    x,y=pt(n); j=np.argmin(abs(x-.8)); u=x<=x[j]; B.plot(x[u],y[u]/y[j]*h(x[j])/np.array([h(z) for z in x[u]]),k+'-',color=c,mfc='w' if k=='s' else c,ms=4,lw=.8,label=n.replace(' (1)','').replace('2A','$_2$A').replace('As2','As$_2$').replace('NbSe2','NbSe$_2$').replace('MgB2','MgB$_2$').replace(', average over directions',''))
B.axhline(1,color='k',lw=1.5); B.set(xlim=(0,.9),ylim=(.5,2.6),xlabel='$T/T_c$',ylabel='chord ratio'); B.legend(fontsize=7.5); f.tight_layout(); f.savefig(sys.argv[1]+'/curve.pdf'); print('figure written')

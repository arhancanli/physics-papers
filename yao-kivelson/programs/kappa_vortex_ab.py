"""Certified lower bounds for eps(kappa) = 9 ( -1/4 <sqrt(E^2+(12 kappa)^2)>_vortex pattern + 1/4 <|E|>_vortex-free ), kappa=0 operators.
By concavity and evenness in kappa this is a lower bound for 9(e_kappa(vortex pattern)-e_kappa(vortex-free)).
Program A: quadrature on the doubled matrix [[h,m],[m,-h]]. Program B: P(y^2+mu^2)>=sqrt(y^2+mu^2) for the proved polynomial P of program_b.py, exact moments."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys,os,json
H=os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction as Fr
from math import comb
import numpy as np, honeycomb_a as HA, honeycomb_b as HB
R,C,V,F,intra,N,D=HA.P
def progA(m,n=60):
    j=np.arange(N); Q=(np.r_[R,R+N,j+N],np.r_[C,C+N,j],np.r_[V,-V,np.full(N,m)],np.r_[F,F,np.zeros((N,2),int)],np.zeros(2*len(R)+N,bool),2*N,D)
    up=HA.upper(Q,1.,n)/2; G=1500; d=2*np.pi/G; k=(np.arange(G)+.5)*d; c=np.sinc(d/2/np.pi)
    f=np.abs(1+c*(np.exp(1j*k)[:,None]+np.exp(1j*k)[None,:])).mean()*2*(1-1e-10); return (f-up)/4*9
b=HB.b; walks=HB.walks
def progB(ms,deg=45):
    M=Fr(301,100); m0=walks(1,None,deg); mv=walks(3,b.cart(1,.5),deg); lo=b.poly_bound(m0,M,-1)[1]*M; P,_,_=b.poly_bound(mv,M,1); out=[]
    for m in ms:                               # units: y=E/2, mu=m/2=6 kappa; t=(y^2+mu^2)/M^2, <t^i> from the binomial theorem
        mu2=(m/2)**2; assert 9+mu2<=M*M
        up=sum(P[i]*sum(comb(i,r)*mv[r]*mu2**(i-r) for r in range(i+1))/M**(2*i) for i in range(deg+1))*M; out.append(float((lo-up)*9/2))
    return out
ks=[Fr(0),Fr(1,2000),Fr(1,1000),Fr(14,10000)]; B=progB([12*k for k in ks]); res={}
for k,vb in zip(ks,B):
    va=float(progA(12*float(k))); res["%g"%float(k)]=[va,vb]; print("kappa=%g: program A eps>=%.5f, program B eps>=%.5f"%(float(k),va,vb),flush=True)
json.dump(res,open(H+'/data/eps_kappa.json','w'))

# Radii above 72 (programs 1 and 2 leave them out). Let m=max(a,b)>=72. Then k12^2+k13^2=5(a^2+b^2)/4+2a.b>=.45 m^2, a^2b^2/T^2<=1, M^-1<=4/(.5*.0243)<330 for every q, so
# norm^2 <= 330^2 * 8 pi^2 * 2 * int_72^oo 2m dm sum_{cc'} sup{F_c(k)F_c'(k'): k^2+k'^2>=.45 m^2}, F_c(k)=(sum_l sqrt(mult) k^l sum_a|c_a|e^{-alpha_a k^2})^2, through monotone majorants in k^2 on a partition.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np; from p2_base import TT,NT,AL; from math import pi,sqrt
h=.5; Y=np.arange(0,40000,h); k1=np.sqrt(Y+h); F=np.zeros((NT,len(Y))) # upper bound of F on [y,y+h]: k^l at the right end, exponential at the left end
for t in range(NT):
    for l,c in zip(TT[t][3],TT[t][4]): F[t]+=sqrt((2*TT[t][2]+1)/(4*pi))*k1**l*(np.exp(-np.outer(Y,AL))@np.abs(c))
F=F**2; E=np.maximum.accumulate(F[:,::-1],1)[:,::-1]; tot=0. # E(y)=sup of F over k^2>=y
for m in range(72,250):
    S=.45*m*m; n=400; y=np.arange(n+1)*S/n; e=E[:,(y/h).astype(int)].sum(0); tot+=((e[:-1]*e[::-1][1:]).max())*((m+1)**2-m**2)
v=sqrt(330.**2*16*pi**2*tot); print('RESULT radii above 72: weighted norm <= %.1e'%v,'OK' if v<1e-9 else 'FAIL')

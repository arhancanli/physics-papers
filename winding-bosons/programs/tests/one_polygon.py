# Set one. (A) Section 8: good points keep w under displacements below r0. (B) Section 9: merging neighbouring windows does not change the winding and keeps the modulus. Controls must fail.
import math, sys
import numpy as np
rng=np.random.default_rng(5); bad=[]
def wind(z): return np.rint(np.angle(np.roll(z,-1,-1)/z).sum(-1)/(2*math.pi)).astype(int)
def unit(n,m): r=np.sqrt(rng.random((n,m))); return r*np.exp(2j*math.pi*rng.random((n,m)))
rho,r0=.33,.0026; cnt=0; ch=0; cc=0
for t in range(400):
    nu=int(rng.integers(4,9)); z=rho*(1+.004*rng.random((4000,nu)))*np.exp(1j*(rng.random((4000,1))*7+np.cumsum(rng.choice([2.7,-2.7,2.75,-2.75,.4,-1.2],(4000,nu)),1))); d=2*rho-4*r0
    good=(abs(z)>rho).all(1)&(abs(z-np.roll(z,-1,1))<d).all(1); z=z[good]; cnt+=len(z); w=wind(z); u=unit(*z.shape); ch+=int((wind(z+r0*u)!=w).sum())
    cc+=int((wind(z+40*r0*u)!=w).sum())
print('A good points %d, winding changed by displacements below r0: %d; control with displacements up to 40 r0: %d'%(cnt,ch,cc))
if not(cnt>20000 and ch==0 and cc>0): bad.append('A')
def merge(z,p): a,b=z[0::2],z[1::2]; pa,pb=p[0::2],p[1::2]; return (pa*a+pb*b)/(pa+pb),pa+pb
tot=fail=low=c1=0
for t in range(20000):
    f=int(rng.choice([1,6])); n=2*int(rng.integers(12,40) if f==1 else rng.integers(3,12)); k=int(rng.integers(-2,3)); ph=2*math.pi*k*np.arange(n)/n+(.05 if f==1 else .5)*rng.normal(size=n)*rng.random()
    z=(.4+.6*rng.random())*np.exp(1j*ph)*(1+(.1 if f==1 else .4)*rng.random(n)); p=1+.01*rng.random(n); d=abs(z-np.roll(z,-1)).max(); r=abs(z).min(); y,_=merge(z,p)
    if f==1 and 3*d<2*(r-d):
        tot+=1; fail+=wind(y)!=wind(z); low+=abs(y).min()**2<r*r-d*d/4-1e-12
    if f!=1 and d<2*r: c1+=wind(y)!=wind(z)
print('B polygons %d: winding changed %d, modulus bound violated %d; control without the condition 3d<2(r-d): changed %d'%(tot,fail,low,c1))
if not(tot>1000 and fail==0 and low==0 and c1>0): bad.append('B')
print('RESULT PASS' if not bad else 'RESULT FAIL %s'%bad); sys.exit(1 if bad else 0)

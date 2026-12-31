# Random models with a many-level pair operator: the three statements about H_c2, and controls that must fail.
import numpy as np, resource, sys
from scipy.special import digamma, zeta
from curve import g, h, k, Ga, C7
from scipy.optimize import brentq
from models_core import *
rng=np.random.default_rng(11); xs=np.geomspace(.004,60,13)
def model(two):
    K=9; vs=rng.normal(size=(K,2))*np.exp(rng.normal(size=(K,1))*rng.uniform(0,.9)); mu=rng.dirichlet(np.ones(K))
    Q,_=np.linalg.qr(rng.normal(size=(K,K))+1j*two*rng.normal(size=(K,K))); U=(Q.T/np.sqrt(mu))[:3]; d=np.array([0,0 if two else rng.exponential(1.),rng.exponential(2.)])
    ph=(abs(U[:1+two])**2).mean(0); T=np.einsum('k,ki,kj->ij',mu*ph,vs,vs); e,O=np.linalg.eigh(T); D=np.linalg.det(T)**.25; vs=(vs@O/np.sqrt(e))*D   # area-preserving frame in which T is round
    return vs,mu,U,d
a=np.diag(np.sqrt(np.arange(1,NL)),1); px=(a+a.T)/2**.5; py=(a-a.T)/(1j*2**.5)
n1=int(sys.argv[1]) if len(sys.argv)>1 else 60; bad=[0]*4; lo1=lo2=loc=9
for q in range(2*n1):
    two=q%2; vs,mu,U,d=model(two); f=np.array([F(x,vs,mu,U,d) for x in xs]); t=np.exp(-f); tmax=max(globals().get('tmax',0),t[-1]); Q=xs/f; bad[1]+=bool(np.any(np.diff(Q)<-1e-9*Q[1:]))
    if not two: w=np.sqrt(np.linalg.det(np.einsum('k,ki,kj->ij',mu*abs(U[0])**2,vs,vs))); H=C7*w*xs*t*t; r=H/(C7*t*t*Gi(f)); lo1=min(lo1,r.min()); cold1=min(globals().get('cold1',9),r[-1]); bad[0]+=r.min()<1-1e-5
    else:
        A=np.zeros((2*NL,)*2,complex)
        for j in range(len(mu)): x=vs[j,0]*px+vs[j,1]*py; A+=mu[j]*np.kron(np.outer(U[:2,j].conj(),U[:2,j]),x@x)
        J=np.r_[0:NL-2,NL:2*NL-2]; E=np.linalg.eigvalsh(A[np.ix_(J,J)])[0]; r=E*xs/gi(f); lo2=min(lo2,r.min()); bad[2]+=r.min()<1-1e-5; H=C7*E*xs*t*t; loz=(H/(C7*t*t*Gi(f))).min(); lo3=min(globals().get('lo3',9),loz); cold2=min(globals().get('cold2',9),(H/(C7*t*t*Gi(f)))[-1])
    c=xs/Gi(f); m=t>.6; r=min((c[i]/c[j] for j in np.flatnonzero(m) for i in range(j+1,len(xs))),default=9); loc=min(loc,r); bad[3]+=r<1-1e-5
print('%d models with one gap component, %d with two; %d levels, %d fields'%(n1,n1,NL,len(xs)))
print('floor curve h, one component: violations %d, smallest H_c2/floor %.4f'%(bad[0],lo1)); print('H_c2/(T^2 ln(Tc/T)) falls on cooling: %d of %d models'%(bad[1],2*n1))
print('at the highest field (T below %.2f T_c): smallest H_c2/h-curve %.4f with one component, %.4f with two'%(tmax,cold1,cold2)); print('weaker curve k, two components: violations %d, smallest H_c2/k-curve %.3f; smallest H_c2/h-curve %.4f'%(bad[2],lo2,lo3)); print('chord test (upper point above .6 T_c): violations %d, smallest value %.5f'%(bad[3],loc))
# search for a low value with two components: 8 directions, two velocities each, one field; random walk that accepts only lower values
def two(z):
    z=z.reshape(5,16); th=np.tile(np.arange(8)*np.pi/8,2); vs=np.c_[np.cos(th),np.sin(th)]*np.exp(z[0])[:,None]; Q,_=np.linalg.qr((z[1:3]+1j*z[3:5]).T); U=Q.T*4; mu=np.ones(16)/16
    T=np.einsum('k,ki,kj->ij',(abs(U)**2).mean(0)/16,vs,vs); e,O=np.linalg.eigh(T); vs=vs@O/np.sqrt(e); A=np.zeros((2*NL,)*2,complex)
    for j in range(16): x=vs[j,0]*px+vs[j,1]*py; A+=mu[j]*np.kron(np.outer(U[:,j].conj(),U[:,j]),x@x)
    J=np.r_[0:NL-2,NL:2*NL-2]; E=np.linalg.eigvalsh(A[np.ix_(J,J)])[0]; f=F(8.,vs,mu,U,np.zeros(2)); return E*8./Gi(f),np.exp(-f)
best=[]
for st in range(3):
    th=np.tile(np.arange(8)*np.pi/8,2)+np.pi*np.repeat([0,1],8); z=rng.normal(size=80)*(.5 if st else .05)
    if st==0: z[16:32]+=np.cos(th); z[32:48]+=np.sin(th)
    v,t0=two(z); a0=v; s=.3
    for i in range(260):
        y=z+s*rng.normal(size=80)*(rng.random(80)<.3); q,t1=two(y); s=s*1.5 if q<v else max(s*.93,.01)
        if q<v: z,v,t0=y,q,t1
    best.append((v,t0,a0))
print('two components, search: start and lowest H_c2/h-curve '+' '.join('%.3f->%.3f (T=%.2f T_c)'%(c,a,b) for a,b,c in best))
# the cylinder reaches the floor
K=48; th=np.arange(K)*2*np.pi/K; cyl=(np.c_[np.cos(th),np.sin(th)],np.ones(K)/K,np.ones((1,K)),np.zeros(1)); f=F(2.,*cyl); print('cylinder at t=%.3f: H_c2/floor %.7f'%(np.exp(-f),1/np.sqrt(1)*2*.5/Gi(f)))
print('CONTROL floor raised by 1 per cent, cylinder: %s'%('refused' if 1./Gi(f)<1.01 else 'ACCEPTED'))
def spin(s,t):       # cylinder with electron spin, g = 2, slope s in tesla per kelvin
    from curve import q,Z2
    def f(y): b=.671714*s*y/(2*np.pi*t); w=y/(C7*t*t); z=np.sqrt(w*Z2); return float(q@(.5*(digamma(.5+1j*(z+b)).real+digamma(.5+1j*(z-b)).real)-digamma(.5)))+np.log(t)
    return brentq(f,1e-6,1.)
v=[spin(s,.3) for s in (0,1,2,4,12)]; print('cylinder with spin, slopes 0 1 2 4 12 T/K, t=.3: '+' '.join('%.3f'%x for x in v)); print('CONTROL spin term, slope 2 T/K: %s'%('refused' if v[2]<h(.3)-.01 else 'ACCEPTED'))
qq=[[spin(s,t)/(t*t*-np.log(t)) for t in (.98,.9)] for s in (3.,4.6)]; print('CONTROL H_c2/(T^2 ln) between .98 and .9 T_c with spin, slope 4.6 T/K: %s (slope 3: %s)'%('refused' if qq[1][1]<qq[1][0] else 'ACCEPTED','rises' if qq[0][1]>qq[0][0] else 'falls'))
print('peak %d MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

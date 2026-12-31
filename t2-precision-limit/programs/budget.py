# budget.py: how close can one pulse train come to the common budget of T1 and T2?  numpy and scipy, one thread, below 280 MB, floating point.
# Periodic trains of N hard pulses about one axis, on resonance, reception all the time, T1 781 ms, T2 65 ms. M0, receiver phase, field offset and the other
# relaxation time unknown (the offset and the phase are orthogonal to everything else for these trains). Local optima: lower values for the family.
import numpy as np, sys, time, resource
from scipy.optimize import minimize
# arguments, all optional: N, number of starts, numbers of the weights to run (0 to 6)
r=65/781; N=int(sys.argv[1]) if len(sys.argv)>1 else 72; LAM=(0.,.1,.25,.5,.75,.9,1.); todo=[int(x) for x in sys.argv[3:]] or range(7); t0=time.time(); rng=np.random.default_rng(7)
def shares(A,P,r1=1.,r2=1.,full=False):   # A: batch x N angles; period P in units of T1. State (y,z) and its derivatives for ln T2 and ln T1
    B=A.shape[0];tau=P/N;R1=1/r1;R2=1/(r*r2);E1,E2=np.exp(-tau*R1),np.exp(-tau*R2);X=np.zeros((B,6,7));X[:,range(6),range(6)]=1
    # affine map of one interval acting on (y,z,y2,z2,y1,z1,1)
    D=np.zeros((7,7));D[0,0]=D[2,2]=D[4,4]=E2;D[1,1]=D[3,3]=D[5,5]=E1;D[1,6]=1-E1;D[2,0]=tau*R2*E2;D[5,1]=tau*R1*E1;D[5,6]=-tau*R1*E1;D[6,6]=1
    c,s=np.cos(A),np.sin(A);T=np.zeros((B,7,7));T[:,range(7),range(7)]=1
    def step(V,k):
        Y=V.copy()
        for j in (0,2,4):
            y=V[:,j];z=V[:,j+1];q=c[:,k].reshape((-1,)+(1,)*(y.ndim-1));p=s[:,k].reshape(q.shape);Y[:,j]=q*y+p*z;Y[:,j+1]=q*z-p*y
        return Y
    for k in range(N): T=np.einsum('ij,bjk->bik',D,step(T,k))
    V=np.linalg.solve(np.eye(6)-T[:,:6,:6],T[:,:6,6][...,None])[...,0];V=np.concatenate([V,np.ones((B,1))],1)
    a=2*tau*R2;e=np.exp(-a);J0=(1-e)/2/R2;J1=(1-e*(1+a))/4/R2**2;J2=(2-e*(2+2*a+a*a))/8/R2**3;F=np.zeros((B,3,3))   # integrals of t^n exp(-2 R2 t)
    for k in range(N):
        W=step(V,k);y,y2,y1=W[:,0],W[:,2],W[:,4];g=R2*y
        F[:,0,0]+=y2*y2*J0+2*y2*g*J1+g*g*J2;F[:,0,1]+=y2*y*J0+g*y*J1;F[:,0,2]+=y2*y1*J0+g*y1*J1;F[:,1,1]+=y*y*J0;F[:,1,2]+=y*y1*J0;F[:,2,2]+=y1*y1*J0;V=W@D.T
    F/=P*r/16;x,m,o=(0,1,2);dt=lambda i,j:F[:,min(i,j),max(i,j)]
    d=dt(1,1)*dt(2,2)-dt(1,2)**2+1e-15;s2=dt(0,0)-(dt(0,1)**2*dt(2,2)-2*dt(0,1)*dt(0,2)*dt(1,2)+dt(0,2)**2*dt(1,1))/d
    d=dt(1,1)*dt(0,0)-dt(0,1)**2+1e-15;s1=dt(2,2)-(dt(1,2)**2*dt(0,0)-2*dt(1,2)*dt(0,2)*dt(0,1)+dt(0,2)**2*dt(1,1))/d
    return (s2,s1,dt(0,0)-dt(0,1)**2/dt(1,1),dt(2,2)-dt(1,2)**2/dt(1,1))
def best(lam,P,seeds):
    b=(-1e9,)   # target: lam ln(share T1) + (1-lam) ln(share T2); for lam 0 or 1 the share itself
    def f(v):
        h=1e-6;A=np.concatenate([v[None],v+h*np.eye(N),v-h*np.eye(N)]);s2,s1=shares(A,P)[:2];J=s2 if lam==0 else s1 if lam==1 else lam*np.log(np.maximum(s1,1e-9))+(1-lam)*np.log(np.maximum(s2,1e-9));return -J[0],-(J[1:N+1]-J[N+1:])/2/h
    for q in range(seeds):
        v=rng.normal(size=N)*[.15,.5,1.][q%3];
        if q%2: v[0]=np.pi;v[1:]=abs(v[1:])
        o=minimize(f,v,jac=True,method='L-BFGS-B',options=dict(maxiter=260))
        if -o.fun>b[0]: b=(-o.fun,o.x)
    return b
if __name__=='__main__':
    A=rng.normal(size=(4000,N))*rng.choice([.1,.4,1.5],size=(4000,1));m=[0,0]
    for P in (.5,2.,5.) if 0 in todo else (): s=shares(A,P);m=[max(m[0],(s[0]+s[1]).max()),max(m[1],(s[2]+s[3]).max())]
    good=m[1]<=1+1e-9
    if 0 in todo: print('12000 random trains: largest sum of shares %.4f with all unknown, %.4f with only M0 unknown'%tuple(m),flush=True)
    top=0
    for lam in [LAM[k] for k in todo]:
        rng=np.random.default_rng(int(100*lam)+7);b=max((best(lam,P,int(sys.argv[2]) if len(sys.argv)>2 else 4)+(P,) for P in (1.,2.,3.)),key=lambda x:x[0]);s=[float(x[0]) for x in shares(b[1][None],b[2])];top=max(top,s[2]+s[3])
        print('POINT weight of T1 %.2f: share T2 %.4f, share T1 %.4f, sum %.4f (period %.1f T1); only M0 unknown: sum %.4f'%(lam,s[0],s[1],s[0]+s[1],b[2],s[2]+s[3]),flush=True);print('ANGLES %.2f %.1f '%(lam,b[2])+' '.join('%.5f'%x for x in b[1]),flush=True)
    good&=top<=1+1e-9;print('time %d s, peak %d MB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024)));print('RESULT ALL PASSED' if good else 'RESULT BROKEN')

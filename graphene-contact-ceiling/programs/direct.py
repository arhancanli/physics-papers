# Tuned contacts at 200 nm once more, also at a temperature, at the true length: a third program, transfer matrices at any energy. Strip of M rows across the zigzag lines, contacts on the end cells with real bonds to the neighbouring cells; own transfer-matrix program, any energy.
import numpy as np, resource
from scipy.optimize import minimize
PI=np.pi; K=2*PI/3; HOP=3000.; kB=.08617; rng=np.random.default_rng(5)
def T(E,k,M,L,R):                    # L=(|t1|^2,gA,gB) at the left end, R=(|t2|^2,gA,gB) at the right end; broadcast over E and k
    t=2*np.cos(k/2); n=M-2; X=E*E/t-t+1/t; Y=-E*E/(t*t)+0j; X=np.where(abs(X)<1e-13,1e-13,X); w=np.sqrt(X*X+4*Y); w=np.where((w*X).real<0,-w,w); e=2*Y/(X+w); w=X+2*e   # no cancellation at small E
    ga=n*np.log(E*E/t-t+e+0j); gb=n*np.log(-1/t-e+0j); g=np.maximum(ga.real,gb.real); A=np.exp(ga-g); B=np.exp(gb-g); o=-E/t
    l=E+1j*L[2]-L[0]/(E+1j*L[1]); r=E+1j*R[1]-R[0]/(E+1j*R[2]); D=(A*(((X+e)*l+o)*r-(-o*l+e))+B*((e*l-o)*r-(o*l+X+e)))/w
    return 4*abs(l.imag*r.imag)*np.exp(-2*g)/abs(D)**2
def dense(E,k,M,L,R):                # control: whole matrix
    t=2*np.cos(k/2); H=np.zeros((2*M,2*M),complex)
    for j in range(M):
        x=t if 0<j<M-1 else np.sqrt((L if j==0 else R)[0]); H[2*j,2*j+1]=H[2*j+1,2*j]=x
        if j<M-1: H[2*j+1,2*j+2]=H[2*j+2,2*j+1]=1
    g=np.zeros(2*M); g[0],g[1],g[-2],g[-1]=L[1],L[2],R[1],R[2]; G=np.linalg.inv(E*np.eye(2*M)-H+1j*np.diag(g))
    S=G*np.outer(1,1); return sum(4*g[i]*g[j]*abs(G[i,j])**2 for i in (0,1) for j in (2*M-2,2*M-1))
SC=lambda M:np.sqrt(3)/2*(M-2)
def loc(x,u,M,cap):                  # per end: slope c, zero z=a+ib (units 1/(n sqrt3/2)), ln gA, ln gB
    x=np.clip(x,-60,60); c=cap/(1+np.exp(-x[0])); return c*c*((u-x[1])**2+x[2]**2)/SC(M)**2,np.exp(x[3])+1e-30,np.exp(x[4])+1e-30
def sig(x,E,u,du,M,cap):             # u=n ln t near the valley K, momentum decreasing
    k=2*np.arccos(np.exp(u/(M-2))/2); w=du/np.sqrt(4*np.exp(-2*u/(M-2))-1)*np.sqrt(3)   # exact measure
    return (T(E,k,M,loc(x[:5],u,M,cap),loc(x[5:],u,M,cap))*w).sum(-1)/2*M/(M-2)
p=(.3,.2,.7),(.05,.4,.1); w=max(abs(T(e,k,9,*p)/dense(e,k,9,*p)-1) for e in (0.,.13,-.4) for k in (1.9,2.05,2.3)); print('ok    transfer matrices against the whole matrix %.0e'%w)
M=939; u=np.arange(-30,30,.1)+.03; bad=w>1e-9; Z=np.zeros((1,1)); fine=np.arange(-30,30,.02)+.003
def temp(TK): return (2*kB*TK*np.arctanh((np.arange(12)+.5)/12)/HOP)[:,None]                     # T is even in E here
def climb(TK,x,it): f=lambda x:-sig(x,Z if TK==0 else temp(TK),u,.1,M,2.).mean(); return minimize(f,x,method='L-BFGS-B',options=dict(maxiter=it,eps=1e-6)).x
def start(): return np.r_[1.,rng.normal(1,2),rng.exponential(1),rng.uniform(-14,-3),rng.uniform(-3,1),1.,rng.normal(1,2),rng.exponential(1),rng.uniform(-3,1),rng.uniform(-14,-3)]
val=lambda x,TK:sig(x,Z if TK==0 else temp(TK),fine,.02,M,2.).mean()
best=max((climb(0,start(),150) for _ in range(14)),key=lambda x:val(x,0)); print('across the zigzag lines, no potential, 939 rows = 200 nm, both valleys tuned: sigma %.3f x 4/pi'%val(best,0)); bad|=not 2.9<val(best,0)<3.2; x=best
t2=np.exp(2*fine/(M-2)); r=[]
for TK in (1,4,10):
    x=max((climb(TK,y,60) for y in (x,start(),start(),start(),start())),key=lambda y:val(y,TK)); r.append(val(x,TK))
    plain=(T(temp(TK),2*np.arccos(np.sqrt(t2)/2),M,(t2,1.,1e-300),(t2,1e-300,1.))*.02/np.sqrt(4/t2-1)*np.sqrt(3)).sum(-1).mean()/2*M/(M-2); print('contacts tuned at %d K: %.3f, ordinary contact -i %.3f'%(TK,r[-1],plain),flush=True)
# a bond that is changed only inside the end cell (a flux) can close the contact at one valley, not at both
k0=2*np.arccos(np.exp(fine/(M-2))/2); o=[]
for sg in (1,-1):
    E=[]
    for y in (best[:5],best[5:]): ks=K-y[1]/SC(M); E.append((abs(2/(1+np.exp(-y[0]))*(np.exp(1j*sg*k0)-np.exp(1j*ks)+y[2]/SC(M)*np.exp(1j*K)))**2,np.exp(y[3]),np.exp(y[4])))
    o.append((T(0.,k0,M,*E)*.02/np.sqrt(4*np.exp(-2*fine/(M-2))-1)*np.sqrt(3)).sum()/2*M/(M-2))
print('bond changed only inside the end cell: valley K %.3f, valley -K %.3f, both %.3f'%(o[0],o[1],sum(o)/2))
print('CONTROL one flux tunes both valleys: '+('refused' if o[1]<1.2 else 'ACCEPTED')); print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('RESULT '+('FAIL' if bad else 'ok'))

# Test set one, floating point: the whole protocol of Sections 4 and 5 (measurement strength that depends on time, feedback) round by round on the ring of 4 in a
# random state.  2 Re E<f,Delta S^-> - E<f,Delta f>  is compared with  (1/2) int sum W0 e^{-2 lambda} - (mu/2) int Tr Z ; in the limit this is an identity for every state.
import numpy as np
from functools import reduce
from scipy.linalg import solve_continuous_lyapunov
rng=np.random.default_rng(11); V=4; d=1; I2=np.eye(2); sm=np.array([[0,0],[1,0]],float)
Sm=[reduce(np.kron,[sm if y==x else I2 for y in range(V)]) for x in range(V)]; eps=np.array([1,-1,1,-1])
def fun(D,f): l,v=np.linalg.eigh((D+D.conj().T)/2); return (v*f(l))@v.conj().T
A=np.array([.9,-.4,.7,.5]); Dl=np.zeros((V,V),complex); bonds=[(0,1),(1,2),(2,3),(3,0)]
for (x,y),a in zip(bonds,A): Dl[x,x]+=1;Dl[y,y]+=1;Dl[x,y]-=np.exp(1j*a);Dl[y,x]-=np.exp(-1j*a)
W0=np.diag([1.,.3,.05,.6]).astype(complex); q=fun(Dl,lambda x:x**-.5); W0/=np.linalg.eigvalsh(q@W0@q)[-1]
psi=rng.normal(size=16)+1j*rng.normal(size=16); psi/=np.linalg.norm(psi); rho=np.outer(psi,psi.conj()); s=.7; mu=.8
def run(n,flip=False):
    h=s/n; e2=np.ones(V); Vh=np.eye(V,dtype=complex); step=[]; gain=0; noise=0; ures=0          # build the schedule from sig=0 (last round) upwards
    for i in range(n):
        def data(sg,Vx):
            Ds=Dl-sg*W0; inv=np.linalg.inv(Ds); om=fun((inv+eps[:,None]*inv*eps)/2,lambda x:x**-.5); Z=solve_continuous_lyapunov(om,W0); return Z,Vx@inv@om@Z
        Z,T1=data(i*h,Vh); Zm,Tm=data((i+.5)*h,Vh-h/2*T1); em=e2+h/2*np.diag(Z).real/mu; lam=np.log(em)/2; E=np.exp(-lam)
        step.append((E[:,None]*Zm/mu*E,Tm*E)); gain+=h/2*(np.diag(W0).real/em).sum(); noise+=h*mu/2*np.trace(Zm).real; e2=e2+h*np.diag(Zm).real/mu; Vh=Vh-h*Tm
    ures=np.abs(Vh.conj().T@Dl@Vh-(Dl-s*W0)).max()
    if not flip: step=step[::-1]                                                                  # time runs from sig=s down to 0
    r0=rho.copy(); r1c=np.zeros((V,16,16),complex); r1=r1c.copy(); r2=np.zeros((V,V,16,16),complex)
    for Dm,Tp in step:
        c=fun(Dm,np.sqrt); B=Tp@np.linalg.inv(c)
        for j in range(V):
            L=sum(c[j,x]*Sm[x] for x in range(V))
            for u,X in ((1,L+L.conj().T),(1j,-1j*(L-L.conj().T))):
                l,v=np.linalg.eigh(X); g=np.exp(-h*(l[:,None]-l[None,:])**2/8); m=np.sqrt(h)*(l[:,None]+l[None,:])/2; co=B[:,j]*u/(2*np.sqrt(h))*h; vd=v.conj().T
                R0,R1,Rc,R2=[vd@r@v for r in (r0,r1,r1c,r2)]
                r2=v@(g*(R2+co[:,None,None,None]*Rc[None]*m+co.conj()[None,:,None,None]*R1[:,None]*m+np.outer(co,co.conj())[:,:,None,None]*R0*(1+m*m)))@vd
                r1=v@(g*(R1+co[:,None,None]*R0*m))@vd; r1c=v@(g*(Rc+co.conj()[:,None,None]*R0*m))@vd; r0=v@(g*R0)@vd
    lin=sum(Dl[x,y]*np.trace(r1c[x]@Sm[y]) for x in range(V) for y in range(V)); quad=sum(Dl[x,y]*np.trace(r2[y,x]) for x in range(V) for y in range(V))
    o=e2**-.5; bond=max(abs(np.trace(r0@Sm[x].T@Sm[y])-o[x]*o[y]*np.trace(rho@Sm[x].T@Sm[y])) for x,y in bonds)
    return (2*lin-quad).real,gain-noise,ures,bond
for n in (25,50,100,200): a,b,u,bo=run(n); print("rounds",n,"simulated %.6f formula %.6f difference %.1e | V^*DeltaV-Delta_s %.1e | bond factor %.1e"%(a,b,abs(a-b),u,bo),flush=True)
a,b,u,bo=run(100,True); print("CONTROL reversed time order: difference %.1e (must not go to 0)"%abs(a-b))

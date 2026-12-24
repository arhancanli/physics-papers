# The inequality (A.7) on pair magnets: rings of four and six blocks, random W, random gauge field, alpha, c1, s, theta1; own integration with
# the matrix Gamma that is not even.  For the pair magnet itself the operator inequality holds with zeta = 1 and without errors.
import numpy as np, scipy.linalg as sl
rng=np.random.default_rng(5)
def ops(n):
    sm=np.array([[0,0],[1,0.]]); sz=np.diag([.5,-.5]); f=lambda m,i:np.kron(np.kron(np.eye(2**i),m),np.eye(2**(n-1-i)))
    return [f(sm,i) for i in range(n)],[f(sz,i) for i in range(n)]
def run(n,alpha,c1,s,th1,A,W0,steps=60,mix=None):
    Sm,Sz=ops(n); Sp=[x.T for x in Sm]; Adj=np.zeros((n,n),complex); dim=2**n
    for x in range(n): y=(x+1)%n; Adj[x,y]+=np.exp(1j*A[x]); Adj[y,x]+=np.exp(-1j*A[x])
    def H(ad): 
        h=np.zeros((dim,dim),complex)
        for x in range(n): y=(x+1)%n; b=ad[x,y]*Sp[x]@Sm[y]; h+=-(b+b.conj().T)+2*alpha*Sz[x]@Sz[y]
        return h
    Lap=2*np.eye(n)-Adj; Hz=H(np.abs(Adj)); HA=H(Adj); e0=np.linalg.eigvalsh(Hz)[0]; w,v=np.linalg.eigh(HA); psi=v[:,0] if mix is None else mix
    lm=np.linalg.eigvalsh(Lap)[0]
    # admissible W: scale random W0 so that W<=Lap
    sc=1/np.linalg.eigvalsh(np.diag(np.sqrt(W0))@np.linalg.inv(Lap)@np.diag(np.sqrt(W0)))[-1]; W=W0*sc
    M=np.eye(n)-c1*Lap; Z=M@np.diag(W)@M; assert np.linalg.eigvalsh(Lap-Z)[0]>-1e-12
    N=s*np.diag(Z).real; mu=lambda t:.5*np.log(1+t*N)
    rho=np.outer(psi,psi.conj()); E_=np.trace(rho@HA).real
    def G(t,r):       # dual generator with Gamma=e^-mu s Z e^-mu; trace of r with G O
        em=np.exp(-mu(t)); Ga=s*(em[:,None]*Z*em[None,:]); out=np.zeros_like(r)
        # G* r = -1/4 sum Ga_xy ( [S+_x,[S-_y,r]] + [S-_y,[S+_x,r]] )   (adjoint of the double commutators)
        for x in range(n):
            for y in range(n):
                if abs(Ga[x,y])<1e-15: continue
                c=lambda a,b:a@b-b@a
                out-=.25*Ga[x,y]*(c(Sp[x],c(Sm[y],r))+c(Sm[y],c(Sp[x],r)))
        return out
    def integrand(t,r):
        em=np.exp(-mu(t)); C=np.array([[np.trace(r@(Sm[x]@Sp[y]+Sp[y]@Sm[x]))/2 for y in range(n)] for x in range(n)]); Cp=em[:,None]*C*em[None,:]
        return np.trace(Cp@Z).real-np.trace(np.linalg.inv(Lap-t*Z)@Z).real/8/s, np.array([(em[x]*em[(x+1)%n])*np.trace(r@(Adj[x,(x+1)%n]*Sp[x]@Sm[(x+1)%n])).real for x in range(n)]), np.array([(em[x]*em[(x+1)%n])**2*np.trace(r@Sz[x]@Sz[(x+1)%n]).real for x in range(n)])
    h=th1/steps; t=th1; I=0; tr=[]
    f0=integrand(t,rho)
    for k in range(steps):
        k1=G(t,rho);k2=G(t-h/2,rho+h/2*k1);k3=G(t-h/2,rho+h/2*k2);rm=rho+h/2*k2;k4=G(t-h,rho+h*k3); mid=integrand(t-h/2,rho+h/2*(k1+k2)/2)
        rho=rho+h/6*(k1+2*k2+2*k3+k4); t-=h; f1=integrand(max(t,0),rho); I+=h/6*(f0[0]+4*mid[0]+f1[0]); f0=f1
    dE=np.trace(rho@HA).real-E_
    return E_-e0,dE,I,(E_+dE-e0)-I,W.sum(),lm
bad=0;mn=9;cnt=0
for n in(4,6):
    for trial in range(60 if n==4 else 12):
        A=rng.uniform(-np.pi,np.pi,n); W0=rng.random(n)**rng.integers(1,8)+1e-3; al=rng.random(); c1=rng.uniform(0,.25); s=10**rng.uniform(-1.5,.5); th=rng.uniform(.05,.95)
        r=run(n,al,c1,s,th,A,W0,steps=30 if n==4 else 16); cnt+=1; mn=min(mn,r[3]); bad+=r[3]<-1e-7
        if trial<3: print(n,'E(A)-E0 %.4f  dE %.4f  I %.4f  slack %.5f sumW %.4f'%r[:5])
print('RESULT seven_rings: cases',cnt,'violations',bad,'smallest slack %.3e'%mn)

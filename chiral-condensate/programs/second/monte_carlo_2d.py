# SU(3) on the 4x4 lattice, exact determinants, Metropolis: full non-linear Gaussian domination with random site sources, bond identity; controls with wrong signs. usage: SWEEPS [SEED]
import numpy as np, itertools, sys, warnings
from scipy.linalg import expm
warnings.filterwarnings('ignore')
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 5); L=(4,4); d=2; S=list(itertools.product(range(4),range(4))); ix={s:i for i,s in enumerate(S)}; V=16
def nb(s,mu,k=1): t=list(s); t[mu]=(t[mu]+k)%4; return tuple(t)
good=[]
def run(beta,m,bc,flux,sweeps):
    if bc==-1 and flux: good.append(False)
    sg=np.ones((V,2)); 
    for s in S:
        for mu in range(2): sg[ix[s],mu]=((-1)**s[0] if (mu==1 and flux) else 1)*(bc if s[mu]==3 else 1)
    U=np.tile(np.eye(3,dtype=complex),(V,2,1,1)); K=np.zeros((48,48),complex)
    def put(K,i,mu,u):
        j=ix[nb(S[i],mu)]; K[3*i:3*i+3,3*j:3*j+3]=sg[i,mu]*u; K[3*j:3*j+3,3*i:3*i+3]=-sg[i,mu]*u.conj().T
    for i in range(V):
        for mu in range(2): put(K,i,mu,U[i,mu])
    K+=m*np.eye(48); l=np.linalg.slogdet(K)[1]
    def stap(i,mu):
        nu=1-mu; s=S[i]; a=nb(s,mu); up=U[ix[s],nu]@U[ix[nb(s,nu)],mu]@U[ix[a],nu].conj().T; t=nb(s,nu,-1); return up+U[ix[t],nu].conj().T@U[ix[t],mu]@U[ix[nb(a,nu,-1)],nu]
    Lap=np.zeros((V,V))
    for s in S:
        for mu in range(2): i,j=ix[s],ix[nb(s,mu)]; Lap[i,i]+=1;Lap[j,j]+=1;Lap[i,j]-=1;Lap[j,i]-=1
    P=np.linalg.pinv(Lap); w,Q=np.linalg.eigh(Lap); eps=np.array([(-1)**sum(s) for s in S]); src=[]
    pr=np.random.default_rng(99)
    for k in range(36):
        f=Q[:,1:]@(pr.normal(size=V-1)*w[1:]**(pr.choice([0,.5,1.]))); 
        if k%6==0: f=np.zeros(V); f[0]=1; f[ix[nb(S[0],k//6%2)]]=-1
        if k%6==1: f=eps*1.0
        f=f*pr.choice([.2,1,2,4])/abs(f).max(); src.append((f,.5*f@P@f))
    acc=0; O=[]; X=[]; H=[]; Mb=[]
    for sw in range(sweeps):
        for i in range(V):
            for mu in range(2):
                g=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); g=g+g.conj().T; g-=np.trace(g)/3*np.eye(3); q=expm(1j*rng.choice([.1,.3,1.5])*g)
                new=q@U[i,mu]; K2=K.copy(); put(K2,i,mu,new); l2=np.linalg.slogdet(K2)[1]; dS=beta/3*np.trace((new-U[i,mu])@stap(i,mu).conj().T).real
                if np.log(rng.random())<l2-l+dS: K,l=K2,l2; U[i,mu]=new; acc+=1
        if sw<30: continue
        O.append([[np.exp(np.linalg.slogdet(K+np.diag(np.repeat(f,3)))[1]-l)*np.linalg.slogdet(K+np.diag(np.repeat(f,3)))[0].real for f,_ in src],
                  [(lambda a:a[0].real*np.exp(a[1]-l))(np.linalg.slogdet(K+np.diag(np.repeat(1j*eps*f,3)))) for f,_ in src]])
        G=np.linalg.inv(K); tr=np.array([np.trace(G[3*i:3*i+3,3*i:3*i+3]) for i in range(V)]).real; Mb.append(tr.mean()); x=h=0
        for i in range(V):
            for mu in range(2):
                j=ix[nb(S[i],mu)]; a=G[3*i:3*i+3,3*j:3*j+3]; b=G[3*j:3*j+3,3*i:3*i+3]; x+=tr[i]*tr[j]-np.trace(a@b).real; h+=.5*np.trace(K[3*i:3*i+3,3*j:3*j+3]@b+K[3*j:3*j+3,3*i:3*i+3]@a).real
        X.append(x/32); H.append(h/32)
    O=np.array(O); mean=O.mean(0); er=O.std(0)/np.sqrt(len(O)/4); q=np.array([v for _,v in src]); rat=np.log(np.maximum(mean,1e-300))/q; up=np.log(np.maximum(mean-3*er,1e-300))/q
    print("beta %.1f m %.2f bc %d flux %d acc %.2f | <M> %.3f X %.3f h %.4f =(3-m<M>)/4 %.4f | max ratio logZ(h)/Z(0) to phi(-Lap)^-1phi/2: scalar %.3f pion %.3f (allowed 3) ; with -3 sigma %.3f"%(beta,m,bc,flux,acc/(32*sweeps),np.mean(Mb),np.mean(X),np.mean(H),(3-m*np.mean(Mb))/4,rat[0].max(),rat[1].max(),up.max()),flush=True)
    if bc==-1 and flux: good[-1]=bool(up.max()<=3 and abs(np.mean(H)-(3-m*np.mean(Mb))/4)<1e-6)
n=int(sys.argv[1])
for b in (0.,.5,3.,8.): run(b,.1,-1,1,n)
run(3.,1.,-1,1,n); run(8.,.05,1,1,n); run(8.,.05,-1,0,n)
print("RESULT Monte Carlo 4x4","PASS" if all(good) else "FAIL","(right signs: ratio minus 3 sigma at most 3, bond identity to 1e-6)")

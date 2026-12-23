# First set of tests, floating point: (A) the inequality with one label that depends on the angles, ring of 4 sites, exact diagonalisation;
# (C) a disordered block of 8 x 8 sites; (D) the lattice Green function.   usage: labels_one.py
import numpy as np, itertools, math
rng=np.random.default_rng(5)
def msqrt(M):
    w,v=np.linalg.eigh(M); return (v*np.sqrt(np.clip(w,0,None)))@v.conj().T
def par(D,K):   # parallel sum D:K = D - D (D+K)^-1 D
    n=len(D); return D-D@np.linalg.solve(D+K+1e-13*np.eye(n),D)
# ---------- A: operator inequality with a theta-dependent label (IMS), ring of 4, exact diagonalisation
def ringA(cut,M=20):
    sts=[s for s in itertools.product(range(-cut,cut+1),repeat=4) if sum(s)==0]; ix={s:i for i,s in enumerate(sts)}; n=len(sts)
    S=np.array(sts)
    def hop(c): # operator prod e^{i c_x th_x}
        T=np.zeros((n,n))
        for i,s in enumerate(sts):
            t=tuple(s[a]+c[a] for a in range(4))
            if t in ix: T[ix[t],i]=1
        return T
    hops=[hop([1 if a==x else -1 if a==(x+1)%4 else 0 for a in range(4)]) for x in range(4)]
    g=2*np.pi*np.arange(M)/M; T1,T2,T3=np.meshgrid(g,g,g,indexing='ij'); th=np.stack([T1,T2,T3,0*T1],-1).reshape(-1,4); u=np.exp(1j*th)
    # multiplication operator of F(theta): matrix elements = Fourier coefficients at charge differences
    dif=(S[:,None,:]-S[None,:,:])[:,:,:3]
    def mult(F):
        c=np.fft.fftn(F.reshape(M,M,M))/M**3
        return c[dif[...,0]%M,dif[...,1]%M,dif[...,2]%M]*(np.abs(dif).max(-1)<M/2)
    worst=[9,9]; J=1.
    for U in (0.3,1.,3.):
        kin=np.diag(U/2*(S**2).sum(1)); r=U/2/J
        E0=np.linalg.eigvalsh(kin-J/2*sum(h+h.T for h in hops))[0]
        for trial in range(6):
            fl=[np.pi,2.,1.,.3,np.pi,2.5][trial]; A=rng.normal(size=4); A+= (fl-A.sum())/4
            H=kin-J/2*sum(np.exp(-1j*A[x])*hops[x]+np.exp(1j*A[x])*hops[x].T for x in range(4))
            D=2*np.eye(4,dtype=complex)
            for x in range(4): D[x,(x+1)%4]-=np.exp(1j*A[x]); D[(x+1)%4,x]-=np.exp(-1j*A[x])
            e1=np.array([.5,.5*np.exp(1j*A[0]),0,0]).conj(); e2=np.array([0,0,.5,.5*np.exp(1j*A[2])]).conj(); e2=e2*np.exp(-1j*A[1])
            # e.conj() acts as covariant average: a=sum conj(e) u
            K=rng.choice([.3,1,4])*(np.outer(e1,e1.conj())+np.outer(e2,e2.conj()))+rng.choice([0,.2,1])*np.eye(4)
            W=par(D,K); W=(W+W.conj().T)/2; Z=msqrt(D)-msqrt(D-W); C=np.trace(Z).real
            G=J/2*np.einsum('ti,ij,tj->t',u.conj(),W,u).real-J*math.sqrt(r)*C
            row=e1.conj()-e2.conj(); a=u@row; t=np.abs(a)**2
            dt=2*np.real(np.conj(a)[:,None]*1j*u*row[None,:]); g2=(dt**2).sum(1)
            al=rng.choice([1.,3.,8.]); t0=rng.uniform(.2,2.5)
            f=(np.pi/2)/(1+np.exp(-al*(t-t0))); fp=f*(1-f/(np.pi/2))*al
            F=np.sin(f)**2*G-U/2*fp**2*g2
            X=H-E0*np.eye(n)-mult(F); X=(X+X.conj().T)/2; m=np.linalg.eigvalsh(X)[0]
            X2=H-E0*np.eye(n)-mult(np.sin(f)**2*G*1.0+np.sin(f)**2*J*math.sqrt(r)*C); m2=np.linalg.eigvalsh((X2+X2.conj().T)/2)[0]
            worst=[min(worst[0],m),min(worst[1],m2)]
    return n,worst
ok=True
for cut in (3,4):
    n,(m,m2)=ringA(cut); ok&=m>=0 and m2<-.1; print('A charges up to %d, %d states, 18 cases: smallest eigenvalue of the difference %.4f; control without costs %.4f'%(cut,n,m,m2))
# ---------- C: disordered block: min_v <v,Dv>+kappa|u-v|^2 >= mu delta/(1+mu), kappa=mu/s^2
bad=9
s=8; e=2*np.eye(s)-np.eye(s,k=1)-np.eye(s,k=-1); e[0,0]=e[-1,-1]=1; Dq=np.kron(e,np.eye(s))+np.kron(np.eye(s),e)
for mu in (.1,.5,2.,10.):
    for tr in range(200):
        q=rng.normal(size=2)*rng.choice([.05,.2,1]); Xs,Ys=np.meshgrid(range(s),range(s),indexing='ij')
        u=np.exp(1j*(q[0]*Xs+q[1]*Ys+rng.choice([0,.3,2])*rng.normal(size=(s,s)))).reshape(-1); d=1-abs(u.mean())**2
        W=par(Dq,mu/s**2*np.eye(s*s)); bad=min(bad,np.vdot(u,W@u).real/(mu*d/(1+mu)))
ok&=bad>=1; print('C disordered block: smallest ratio of energy to mu delta/(1+mu) in 800 cases: %.4f (at least 1)'%bad)
# ---------- D: G_m(0) against (1/4pi) ln(32/m^2); c1 bound
for m2 in (1e-1,1e-2,1e-3,1e-4):
    L=4000; p=2*np.pi*(np.arange(L)+.5)/L; e=2-2*np.cos(p); a=e+2+m2; G=np.mean(1/np.sqrt(a*a-4)); print('D m^2=%g G=%.6f (1/4pi)ln(32/m^2)=%.6f'%(m2,G,np.log(32/m2)/4/np.pi)); ok&=abs(G-np.log(32/m2)/4/np.pi)<.05*m2**.5+1e-5
print('RESULT labels_one '+('ok' if ok else 'FAILED')); raise SystemExit(0 if ok else 1)

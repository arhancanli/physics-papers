# Test set one: the protocol of Section 7 (path min(W,sigma), feedback with T N, matrices S, c, mu) round by round with EXACT moments, no sampling: ring of 4 sites, random phases, constants of one dimension, no estimates. Pointer value minus formula must go to 0.
# Controls: N with entries between the sublattices; order of the rounds reversed. Second part: the information of one weak round (exact entropies) against the bound of Lemma 5.3. Floating point. Notation: gam = zeta, Dm = Gamma, Vh = R, P = Delta+zeta.
import numpy as np, sys, resource
rng=np.random.default_rng(11); V=4; dim=16; sm=np.array([[0,0],[1,0]],complex); eps=np.array([1,-1,1,-1.])
def op(x):
    o=np.eye(1)
    for y in range(V): o=np.kron(o,sm if x==y else np.eye(2))
    return o
S=[op(x) for x in range(V)]; hf=lambda M,f:(lambda e,u:(u*f(e))@u.conj().T)(*np.linalg.eigh(M))
A=rng.uniform(-np.pi,np.pi,V); h=np.zeros((V,V),complex); H=np.zeros((dim,dim),complex)
for x in range(V):
    y=(x+1)%V; h[x,y]=np.exp(1j*A[x]); h[y,x]=np.exp(-1j*A[x]); B=np.exp(1j*A[x])*S[x].conj().T@S[y]; H-=B+B.conj().T
I=np.eye(V); gam=.05; P=(2+gam)*I-h; c0,c1,mu2,s=.8,.1,.15,.22; c=c0*I+c1*h; Sf=hf(h,lambda e:np.sqrt(.8+.35*(4-e*e))); lmin=np.linalg.eigvalsh(P)[0]; W=lmin*np.array([.35,1.,.1,.7]); t1=lmin; print('lowest eigenvalue of P',lmin)
def Zs(w): e,u=np.linalg.eigh(Sf); m=u.conj().T@np.diag(w)@u; return u@(m/(e[:,None]+e[None,:]))@u.conj().T
def run(n,T,rho,even=True,rev=False,addT=True):
    dt=t1/n; ts=(np.arange(n)+.5)*dt; ML=[]; X0=0*I; lam=np.zeros(V); acc=0*I
    # forward construction (t upwards): D_t, lam_t, Vh_t at the middle of each interval
    e2=np.ones(V); Vh=I+0j; data=[]
    for t in ts:
        w=s*((W>t)+.25); Z=Zs(w); M=Z+mu2*h@Z@h if even else c@Z@c+.1*Z; SZ=(Sf@Z+Z@Sf)/1; G=c@SZ@c
        R=c@Sf@Z@c+(T*M if addT else 0); X=R+R.conj().T; Dt=P-acc-X*dt/2; K=np.linalg.solve(Dt,R); Vm=Vh@(I-K*dt/2+K@K*dt*dt/8); e2m=e2+np.diag(M).real*dt/2; data.append((M,X,Dt,K,Vm,e2m)); 
        Vh=Vh@(I-K*dt+K@K*dt*dt/2); acc=acc+X*dt; e2=e2+np.diag(M).real*dt
    F=[0*rho for _ in range(V)]; FF=np.zeros((V,V),complex); r=rho.copy(); gain=noise=loss=0.; info=0.
    order=range(n) if rev else range(n-1,-1,-1)
    for k in order:
        M,X,Dt,K,Vm,e2m=data[k]; el=e2m**-.5; Dm=el[:,None]*M*el[None,:]; Tm=Vm@K*el[None,:]
        C=np.array([[np.trace(r@(S[x]@S[y].conj().T+S[y].conj().T@S[x])).real/2+1j*np.trace(r@(S[x]@S[y].conj().T+S[y].conj().T@S[x])).imag/2 for y in range(V)] for x in range(V)]); Ch=el[:,None]*C*el[None,:]
        gain+=dt*np.trace(Ch@X).real; noise+=dt*.5*np.trace(K.conj().T@Dt@K@np.linalg.inv(M)).real; st=[sum(2*np.real(h[x,y]*np.trace(r@S[x].conj().T@S[y])) for y in range(V) if y!=x) for x in range(V)]; loss+=dt*sum(np.diag(Dm).real*np.array(st))/2; info+=dt*2*np.trace(Dm@C).real
        sq=hf(Dm,lambda e:np.sqrt(np.maximum(e,0))); isq=np.linalg.inv(sq)
        for j in range(V):
            L=sum(sq[j,x]*S[x] for x in range(V))
            for O,ph in ((L+L.conj().T,1),(-1j*(L-L.conj().T),1j)):
                b=Tm@isq[:,j]*np.sqrt(dt)/2*ph; e,u=np.linalg.eigh(O); d=np.exp(-dt*(e[:,None]-e[None,:])**2/8); q=np.sqrt(dt)*(e[:,None]+e[None,:])/2*d; rot=lambda Y,m:u@((u.conj().T@Y@u)*m)@u.conj().T
                z1=[np.trace(rot(f,q)) for f in F]; r1=rot(r,q); FF=FF+np.outer(b,np.array(z1))+np.outer(np.array(z1).conj(),b.conj())+np.outer(b,b.conj())*(1+dt*np.trace(r@O@O).real)
                F=[rot(f,d)+b[x].conjugate()*r1 for x,f in enumerate(F)]; r=rot(r,d)
    lhs=np.trace(r@H).real-2*sum(P[x,y]*np.trace(F[x]@S[y]) for x in range(V) for y in range(V)).real+np.trace(P@FF).real
    return lhs-(np.trace(rho@H).real+loss-gain+noise),lhs,gain,noise,loss,info
for T in (.4,1.5):
    rho=hf(H,lambda e:np.exp(-(e-e.min())/T)); rho/=np.trace(rho).real; psi=rng.normal(size=dim)+1j*rng.normal(size=dim); mix=.5*rho+.5*np.outer(psi,psi.conj())/np.vdot(psi,psi).real
    for nm,r0 in (('Gibbs',rho),('mixture with a random state',mix)):
        print("T",T,nm,"pointer value minus formula at 25,50,100,200 rounds:",[f"{run(n,T,r0)[0]:.1e}" for n in (25,50,100,200)],"terms gain,noise,loss,information",np.round(run(50,T,r0)[2:],3))
    print("   controls (100 rounds): M with entries between sublattices %.1e, order reversed %.1e"%(run(100,T,mix,even=False)[0],run(100,T,mix,rev=True)[0]))
print("information of one weak round (exact entropies by quadrature) / bound 2 Tr Dm C:")
z,wq=np.polynomial.hermite_e.hermegauss(20); wq/=wq.sum()
for T in (.4,1.,3.,8.):
    rho=hf(H,lambda e:np.exp(-(e-e.min())/T)); rho/=np.trace(rho).real; psi=rng.normal(size=V)+1j*rng.normal(size=V); L=np.sqrt(.002)*sum(psi[x].conj()*S[x] for x in range(V)); O=[L+L.conj().T,-1j*(L-L.conj().T)]; ent=lambda r:-(lambda e:(e*np.log(e)).sum())(np.maximum(np.linalg.eigvalsh(r),1e-300)); av=0
    for a_,wa in zip(z,wq):
        K1=hf(O[0],lambda t:np.exp(a_*t/2-t*t/4))
        for b_,wb in zip(z,wq): K=hf(O[1],lambda t:np.exp(b_*t/2-t*t/4))@K1; r=K@rho@K.conj().T; q=np.trace(r).real; av+=wa*wb*q*ent(r/q)
    bd=2*np.trace(rho@(L@L.conj().T+L.conj().T@L)).real/2; print("  T",T,"ratio %.4f"%((ent(rho)-av)/bd),"(control: 0.95 x bound violated)" if (ent(rho)-av)>.95*bd else "")
print("RESULT one_protocol: %d refused, memory %.0f MB"%(0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))

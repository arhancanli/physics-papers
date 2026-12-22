# Exact tests on tiny systems: Lemma 2.1 with an oscillating twist, formula (9.3), Lemma 8.1, and the splitting F* = F1 + F2 of Section 5.2.
# Not part of the proof. Controls must fail.
import numpy as np, scipy.linalg as sl
rng=np.random.default_rng(3)
class Sys:                                   # links: list of (tail,head); plaquettes: list of [(link,sign),...]
    def __init__(s,N,b,links,plaqs,nv):
        s.N,s.b,s.links,s.plaqs,s.nv=N,b,links,plaqs,nv; s.nl=len(links); s.dim=N**s.nl; s.w=2*np.pi/N
        s.n=np.array(np.unravel_index(np.arange(s.dim),(N,)*s.nl)); g=N*N/b; q=np.arange(-60,61); s.q=q; s.wq=np.sqrt(2*np.pi/g)*np.exp(-2*np.pi**2/g*q*q)
        s.kap2=(s.wq*(s.w*q)**2).sum(); s.Q=np.zeros((nv,s.dim),int)
        for l,(x,y) in enumerate(links): s.Q[x]+=s.n[l]; s.Q[y]-=s.n[l]
        s.Q%=N
    def W(s,y): return (s.wq[:,None]*np.cos(s.w*s.q[:,None]*np.ravel(y)[None,:])).sum(0)
    def dW(s,y): return -(s.wq[:,None]*s.w*s.q[:,None]*np.sin(s.w*s.q[:,None]*np.ravel(y)[None,:])).sum(0)
    def d2W(s,y): return -(s.wq[:,None]*(s.w*s.q[:,None])**2*np.cos(s.w*s.q[:,None]*np.ravel(y)[None,:])).sum(0)
    def shift(s,ls,k):                       # permutation index of n -> n + k*sum sign e_l
        m=s.n.copy()
        for l,sg in ls: m[l]=(m[l]+sg*k)%s.N
        return np.ravel_multi_index(m,(s.N,)*s.nl)
    def H(s,lam,K,V,J,c=None):
        c=np.zeros(s.nl) if c is None else c; M=np.zeros((s.dim,s.dim)); i=np.arange(s.dim)
        M[i,i]=-lam*sum(s.W(s.n[l]-c[l]) for l in range(s.nl))+V*(s.Q!=0).sum(0)
        wk=[s.wq[(s.q-k)%s.N==0].sum() for k in range(s.N)]
        for p in s.plaqs:
            for k in range(s.N): M[s.shift(p,k),i]-=K*wk[k]
        for l in range(s.nl):
            for k in (1,-1): M[s.shift([(l,1)],k),i]-=J/2
        return M
sphere=lambda N,b:Sys(N,b,[(0,1)]*3,[[(0,1),(1,-1)],[(1,1),(2,-1)],[(2,1),(0,-1)]],2)
plaq=lambda N,b:Sys(N,b,[(0,1),(1,2),(3,2),(0,3)],[[(0,1),(1,1),(2,-1),(3,-1)]],4)
strip=lambda N,b:Sys(N,b,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],[[(0,1),(5,1),(2,-1),(4,-1)],[(1,1),(6,1),(3,-1),(5,-1)]],6)
print('A. twist h cos(nu t): -(1/beta) d^2 log Tr / de^2 against (A0 - 2 lam^2 sum w|c|^2/(w^2+nu^2))/2 ; bounds 0 <= . <= A0 <= lam |h|^2/b ; filter')
for N,b,V,J,lam,K in ((3,1.,.6,.3,1.2,1.9),(4,1.4,.8,.2,1.6,1.1),(5,1.5,.5,.1,1.,1.5)):
    s=sphere(N,b); h=rng.normal(size=3); H0=s.H(lam,K,V,J); e,U=np.linalg.eigh(H0); om=e-e[0]; psi=U[:,0]
    c=np.array([U.T@(s.dW(s.n[l])*psi) for l in range(3)]); ch=(h@c)[1:]; o=om[1:]
    A0=-lam*sum(h[l]**2*(psi**2*s.d2W(s.n[l])).sum() for l in range(3))
    m=4; beta=2*np.pi*m*4; nu=2*np.pi*m/beta
    def lz(x,st):
        dt=beta/st; tt=(np.arange(st)+.5)*dt
        P=np.eye(s.dim); lg=0; cache={}
        for t in tt:
            a=round(np.cos(nu*t),12)
            if a not in cache: ee,UU=np.linalg.eigh(s.H(lam,K,V,J,x*h*a)-e[0]*np.eye(s.dim)); cache[a]=(UU*np.exp(-dt*ee))@UU.T
            P=cache[a]@P; r=abs(P).max(); P/=r; lg+=np.log(r)
        return lg+np.log(np.trace(P))
    d=.05
    def num_(st): z0=lz(0.,st); D=lambda d:-(lz(d,st)+lz(-d,st)-2*z0)/d**2/beta; return (4*D(d/2)-D(d))/3
    n1,n2=num_(240),num_(480); num=(4*n2-n1)/3
    B=lambda nu:A0-2*lam**2*(ch**2*o/(o**2+nu**2)).sum(); T=3.1; xs=(np.arange(4000)+.5)/4000*T
    S0,S1=s.dW(s.n[0]),s.dW(s.n[1]); com=np.array([np.vdot(S0*psi,U@(np.exp(1j*om*t)*c[1])).imag for t in xs])
    G=(1-np.sinc(o*T/4/np.pi)**4)/o; u=2*xs/T; aT=1-2*np.where(u<1,2*u/3-u**3/3+u**4/8,.5-(2-u)**4/24)
    print(' N',N,'numeric (time step -> 0) %.6f formula %.6f | static formula instead %.6f (control, must differ)'%(num,B(nu)/2,B(0)/2),'| 0 <= %.4f <= A0 %.4f <= %.4f'%(B(0),A0,lam*(h@h)/b),'| commutator int %.6f spectral %.6f'%((aT*com).mean()*T,(c[0,1:]*c[1,1:]*G).sum()))
print('B. signal speed (Lemma 8.1): max over t of |[s_l(t),s_m]| / bound, and the same bound with K reduced to K/3 (control, must exceed 1)')
for name,s,V,J,lam,K in (('strip N=3',strip(3,1.),.7,.15,1.,1.3),('strip N=3 J=0',strip(3,2.),5.,0.,1.,1.),('plaquette N=5',plaq(5,3.),.4,.1,1.,1.)):
    H0=s.H(lam,K,V,J); e,U=np.linalg.eigh(H0); nl,nv=s.nl,s.nv
    A=np.zeros((nl,nl)); Bv=np.zeros((nl,nv))
    for p in s.plaqs:
        for l,_ in p:
            for m,_ in p: A[l,m]+=1
    for l,(x,y) in enumerate(s.links): Bv[l,x]+=1; Bv[l,y]+=1
    k2=s.kap2/s.w
    def gen(K): return np.block([[np.zeros((nl,nl)),K*k2*A+J*s.w*np.eye(nl),np.zeros((nl,nv))],[lam*k2*np.eye(nl),np.zeros((nl,nl)),2*V*Bv],[np.zeros((nv,nl)),J*Bv.T,2*J*np.diag(Bv.sum(0))]])
    smax=max(abs(s.dW(np.arange(s.N)+1)-s.dW(np.arange(s.N)))); out=[]; mm=s.nl-1; sm=s.dW(s.n[mm])
    for t in (.05,.2,.6,1.5,3.):
        E=[sl.expm(gen(k)*t) for k in (K,K/3)]
        for l in ((0,1,mm-1) if s.dim>1000 else (0,1,2)):
            X=(U.T*s.dW(s.n[l]))@U; ph=np.exp(1j*e*t); X=(U@(ph[:,None]*X*ph.conj()[None,:]))@U.T; C=X*(sm[None,:]-sm[:,None])
            v=rng.normal(size=s.dim)+0j
            for _ in range(25): v=C.conj().T@(C@v); r=np.linalg.norm(v); v/=r
            out.append((np.sqrt(r),*(k2*Ek[l,nl+mm]*smax for Ek in E)))
    o=np.array(out); print(' ',name,'max ratio %.3f'%(o[:,0]/o[:,1]).max(),' control %.2f'%(o[:,0]/o[:,2]).max())
print('C. oscillating twist, one plaquette, random points: duality, F* = F1 + F2, Var F2 <= sum c^2/b + s sum y^2')
wd=wr=0; wc=1e9
for case in range(60):
    M=int(rng.integers(2,5)); tau=1.; beta=M*tau; b=rng.uniform(.3,1.5); sg=rng.uniform(1.,6.); nu=2*np.pi/beta*rng.integers(1,3); g=rng.normal(); ph=lambda t:np.exp(1j*nu*t)
    tm=np.arange(M)+rng.uniform(size=M); te=np.sort(rng.uniform(0,beta,size=rng.poisson(3*M)+1)); iv_=(np.searchsorted(tm,te)-1)%M     # interval j: from tm[j] to tm[j+1]
    ce=g*ph(te)                                # twist on n_e = +-nu(t_e): sign absorbed
    R=9; grid=np.array(np.meshgrid(*[np.arange(-R,R+1)]*M,indexing='ij')).reshape(M,-1); ne=np.bincount(iv_,minlength=M)
    lw=-(ne[:,None]*grid**2).sum(0)/(2*b)-sg*((grid-np.roll(grid,1,0))**2).sum(0)/2; lw-=1e-9*(grid**2).sum(0); p=np.exp(lw-lw.max()); p/=p.sum()
    co=np.array([(ce*(iv_==j)).sum() for j in range(M)])/b; X=(co[:,None]*grid).sum(0); direct=(abs(ce)**2).sum()/b-((abs(X)**2*p).sum()-abs((X*p).sum())**2)
    # dual side: free Gaussians x_j (var sg), dq_e (var 1/b); xi_j = x_{j+1}-x_j-sum dq = 2 pi k*_j
    nE=len(te); Lx=np.zeros((M,M+nE))
    for j in range(M): Lx[j,(j+1)%M]+=1; Lx[j,j]-=1
    Lx[iv_,M+np.arange(nE)]=-1; Cv=np.diag(np.r_[np.full(M,sg),np.full(nE,1/b)]); Sig=Lx@Cv@Lx.T; Si=np.linalg.inv(Sig)
    f=np.r_[np.zeros(M),ce]; Kk=np.array(np.meshgrid(*[np.arange(-4,5)]*M,indexing='ij')).reshape(M,-1)*2*np.pi; q=np.exp(-.5*((Si@Kk)*Kk).sum(0)); q/=q.sum()
    def var(f): m=(f@Cv@Lx.T@Si)@Kk; return (f.conj()@Cv@f-(f.conj()@Cv@Lx.T)@Si@(Lx@Cv@f)).real+(abs(m)**2*q).sum()-abs((m*q).sum())**2
    y=np.array([g*(ph(tm[j-1])-ph(tm[j])) for j in range(M)]); c2=g*(ph(te)-ph(tm[iv_])); f2=np.r_[y,c2]; f1=-(g*ph(tm))@Lx
    wd=max(wd,abs(var(f)-direct)/abs(direct)); id_=abs(f1+f2-f).max(); wr=max(wr,var(f2)/((abs(c2)**2).sum()/b+sg*(abs(y)**2).sum()),id_*1e6); wc=min(wc,var(f1)/var(f))
print('  60 cases: relative duality error %.1e ; largest Var F2/bound (and 1e6 x identity error) %.4f <= 1 ; control: dropping F2, smallest Var F1/Var F* = %.4f'%(wd,wr,wc))
print('D. weighted column sums: a(mu,y) <= 10+2cosh(mu)+4cosh(mu/2) on the sphere ; control direction-1 value at the axis')
Y=rng.normal(size=(200000,3)); Y/=np.linalg.norm(Y,axis=1)[:,None]; Y=np.r_[Y,np.eye(3)]
for mu in (1.,2.,3.,5.):
    y=mu*Y; a=4+2*np.cosh(y[:,1])+2*np.cosh(y[:,2])+4*np.cosh(y[:,0]/2)*(np.cosh(y[:,1]/2)+np.cosh(y[:,2]/2)); print('  mu',mu,'max %.5f bound %.5f'%(a.max(),10+2*np.cosh(mu)+4*np.cosh(mu/2)),'speed %.4f v0'%(np.sqrt(a.max())/mu),' vertex sum max %.4f <= %.4f'%((2*np.cosh(y/2)).sum(1).max(),4+2*np.cosh(mu/2)))

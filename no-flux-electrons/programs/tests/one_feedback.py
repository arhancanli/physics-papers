# Sharp test of Section 4 (measurement with the feedback That = (1/2) D^-1 W^{1/2}(1-sig G)^{-1/2} W^{1/2}) on a ring of 4 sites with the space
# (spin 1/2) + (one unpaired state): round by round simulation of the averaged state and of E[conj f_x rho], against the formula. Also rates and star.
import numpy as np, resource
rng=np.random.default_rng(3); I3=np.eye(3)
sm=np.zeros((3,3)); sm[1,0]=1; sz=np.diag([.5,-.5,0]); un=np.diag([0,0,1.])      # basis: pair, empty, unpaired
def at(o,x,n):
    r=np.eye(1)
    for k in range(n): r=np.kron(r,o if k==x else I3)
    return r
n=4; S=[at(sm,x,n) for x in range(n)]; Z=[at(sz,x,n) for x in range(n)]; Un=[at(un,x,n) for x in range(n)]; eps=np.diag([1.,-1,1,-1]); dim=3**n
def sq(M,p=.5):
    w,v=np.linalg.eigh(M); return (v*w**p)@v.conj().T
A=rng.uniform(0,2*np.pi,n); h=np.zeros((n,n),complex)
for x in range(n): h[x,(x+1)%n]=np.exp(1j*A[x]); h[(x+1)%n,x]=np.exp(-1j*A[x])
D=2*np.eye(n)-h; W=rng.uniform(.3,1,n); W=W*(.98/np.linalg.eigvalsh(np.diag(W**.5)@np.linalg.inv(D)@np.diag(W**.5))[-1]); Wh=np.diag(W**.5); Wi=np.diag(W**-.5)
G=Wh@np.linalg.inv(D)@Wh; j=6**.5
psi=rng.normal(size=(dim,3))+1j*rng.normal(size=(dim,3)); rho0=psi@psi.conj().T; rho0/=np.trace(rho0).real
R=[]
for x in range(n):
    o=rng.normal(size=(3,3)); o/=np.linalg.norm(o,2); q=rng.normal(size=(3,3)); q/=np.linalg.norm(q,2); R.append(.15*at(o,x,n)+.15*at(q,x,n)@at(q.T,(x+1)%n,n))
def sim(s,rounds,wrong=False):
    ds=s/rounds; rho=rho0.copy(); F=np.zeros((n,dim,dim),complex); Q=0.; lamrest=None
    sg=s*(1-(np.arange(rounds)+.5)/rounds)                       # time runs from sig=s to 0
    # e^{2 lam}: d e^{2lam}/dsig = M_xx, lam(0)=0
    fine=(np.arange(rounds)+.5)*ds; Ms=[]
    for a in fine:
        N=W[:,None]*np.linalg.inv(D-a*np.diag(W))*W[None,:]; N=(N+eps@N@eps)/2; Ms.append(sq(N)/(2*j**.5))
    e2=1+np.cumsum([np.diag(M).real*ds for M in Ms],axis=0); e2mid=e2-np.array([np.diag(M).real*ds/2 for M in Ms]); lam=np.log(e2mid)/2
    main=noise=0.
    for k in range(rounds):
        i=rounds-1-k; a=fine[i]; l=lam[i]
        if wrong: i2=k; a=fine[i2]; l=lam[i2]; i=i2
        Dm=np.diag(np.exp(-l))@Ms[i]@np.diag(np.exp(-l)); That=.5*np.linalg.inv(D)@Wh@sq(np.eye(n)-a*G,-.5)@Wh; T=That@np.diag(np.exp(-l))
        main+=ds*sum(W[x]*.5*(1-np.trace(rho0@Un[x]).real)*np.exp(-2*l[x]) for x in range(n)); noise+=ds*.5*np.trace(T.conj().T@D@T@np.linalg.inv(Dm)).real
        Rt=sq(Dm); C=T@sq(Dm,-.5)/(2*rounds**.5)*(rounds*ds)**.5      # dw = Dm^{-1/2}(z+iz') sqrt(ds)/2 ; mean of z = sqrt(ds) X
        for jj in range(n):
            L=sum(Rt[jj,x]*S[x] for x in range(n))
            for X,ph in ((L+L.conj().T,1.),(-1j*(L-L.conj().T),1j)):
                w,v=np.linalg.eigh(X); dec=np.exp(-ds*(w[:,None]-w[None,:])**2/8); av=(w[:,None]+w[None,:])/2*ds**.5
                r=v.conj().T@rho@v*dec; Fv=np.array([v.conj().T@F[x]@v*dec for x in range(n)]); c=C[:,jj]*ph
                m=np.array([np.sum(np.diag(Fv[x])*w)*ds**.5 for x in range(n)])          # E[conj f_x z]
                Q+=2*np.real(np.sum(m@(D@c)))+np.real(c.conj()@D@c)*(1+ds*np.real(np.sum(np.diag(r)*w**2)))
                Fv=Fv+c.conj()[:,None,None]*(av*r)[None]; rho=v@r@v.conj().T; F=np.array([v@Fv[x]@v.conj().T for x in range(n)])
    lin=lambda O:2*np.real(sum(D[x,y]*np.trace(F[x]@O[y]) for x in range(n) for y in range(n)))
    return lin(S)-Q,main-noise,lin(R),lam[-1]
for s in (.3,.9):
    for r in (12,24,48,96):
        a,b,c,l=sim(s,r); print(f"s={s} rounds {r}: simulated 2Re E<f,DS>-E<f,Df> = {a:.6f}, formula {b:.6f}, difference {a-b:.2e}; R-term {c:.4f}, bound 0.3*sum W*int(1-sig)^(-1/2) = {.3*W.sum()*2*(1-(1-s)**.5):.4f}",flush=True)
    a,b,c,l=sim(s,48,True); print(f"   control, time reversed: difference {a-b:.2e}")
# rates: electron operator and pair operators, one site
c1=np.array([[0,1.],[0,0]]); zz=np.diag([1.,-1]); up=np.kron(c1,np.eye(2)); dn=np.kron(zz,c1); b=dn@up; bs=b.T; cm=lambda a,b:a@b-b@a
g=lambda X:-.25*(cm(b,cm(bs,X))+cm(bs,cm(b,X))); s3=.5*(up.T@up+dn.T@dn-np.eye(4)); u=(up.T@up-dn.T@dn)@(up.T@up-dn.T@dn)
print("rates per Lambda: c* ->",np.linalg.norm(g(up.T)+.25*up.T),"(1/4); b ->",np.linalg.norm(g(b)+.5*b),"(1/2); S3 ->",np.linalg.norm(g(s3)+s3),"(1); unpaired ->",np.linalg.norm(g(u)),"(0)")
def jD(D,m=6):
    sp=np.array([[0,1.],[0,0]]); sz2=np.diag([.5,-.5]); best=0
    from functools import reduce
    ops=lambda o,x:reduce(np.kron,[o if k==x else np.eye(2) for k in range(m+1)])
    Jp=sum(ops(sp,x) for x in range(1,m+1)); Jz=sum(ops(sz2,x) for x in range(1,m+1)); H=ops(sp,0)@Jp.T+ops(sp.T,0)@Jp-4*D*ops(sz2,0)@Jz
    return np.linalg.eigvalsh(H)[-1]
f=lambda D:max(D+np.sqrt(D*D*(2*m+1)**2+12-m*(m+1)) for m in range(3))
print("star, exact against formula:",[(D,round(jD(D),6),round(f(D),6)) for D in (0,1/9,.3,.46,1.)])
be=0.252731009858663
def a(nu,ka): y=(1-nu)/(1+ka*nu); q=np.linspace(0,y,20001); v=(1-q)/(1+ka*q); return float(np.sum((v[1:]+v[:-1])/2)*(q[1]-q[0])-nu*y),y
for D in (0,1/9,.13882,.23188,.25,.4): nu=np.sqrt(be*f(D)); print(f"Delta={D:.4f} j={f(D):.4f} nu={nu:.5f} a={a(nu,np.sqrt(6/f(D)))[0]:.3e}")
for t,J,U,V in ((0,1,1,0),(.1,1,20,0),(1,1,1000,0),(1,1,400,.02)):
    d=2*V/J; js=f(d)+96*t*t/(U*J); us=1/(1+384*t*t/U**2); nu=np.sqrt(be*js)/us; print(f"model B t,J,U,V={t,J,U,V}: j*={js:.4f} 1-u*={us:.5f} nu*={nu:.5f} a={us*a(nu,np.sqrt(6/js))[0]:.3e}")
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

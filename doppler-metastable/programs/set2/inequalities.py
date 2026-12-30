# Second set, written separately. Floating point tests of the lemmas of Sections 3, 4 and 6: (A) decoupled beam, (B) drift of phi(sigma), (C) exponential
# moments, (D) resonant pairs with a relative phase of the standing waves, (E) the elimination identity with the complete generator in d = 1.
import numpy as np
rng=np.random.default_rng(20261225)
gx,gw=np.polynomial.legendre.leggauss(10);nph=16
K=np.array([[np.sqrt(1-u*u)*np.cos(t),np.sqrt(1-u*u)*np.sin(t),u] for u in gx for t in 2*np.pi*(np.arange(nph)+.5)/nph]);W=np.repeat(gw/2/nph,nph)
r=lambda x,a,b:1/((x+a)**2+b*b)
# (A) decoupled beam lemma: for every p a beam nu with |k.nu-k.nu'|>=1/2 (k=p+nu) for all nu'!=nu and r_nu(p)>=c*rho(p)
for d in(2,3):
    nus=np.concatenate([np.eye(d),-np.eye(d)]);worst=9;none=0;a,b=2.5,1.
    for sc in(1,3,6,30,1000):
        P=rng.uniform(-sc,sc,(40000,d));P[:9000]=np.round(P[:9000]*2)/2;P[9000:14000,1]=P[9000:14000,0]+rng.choice([-1,1],5000)*rng.uniform(.5,1.5,5000)
        rn=np.array([r(P@n,a,b) for n in nus]);best=np.zeros(len(P))
        for i,n in enumerate(nus):
            k=P+n;kn=k@n;gap=np.min([abs(kn-k@m) for j,m in enumerate(nus) if j!=i],axis=0);best=np.maximum(best,np.where(gap>=.5-1e-12,rn[i],0))
        none+=(best==0).sum();worst=min(worst,(best/rn.sum(0)).min())
    print(f"(A) d={d}: points without decoupled beam {none}, min over p of max_decoupled r_nu/rho = {worst:.4f}")
# (B) drift inequality for phi(sigma) with moderate constants (kap=.05, l=150), quadrature over the sphere
def phi(x,l,kap):
    lp=l*np.exp(1/kap);F=lambda y:kap*(y*y*np.log(y/l)-y*y/2+l*l/2);x=np.asarray(x,float)
    return np.where(x<=l,0,np.where(x<=lp,F(np.maximum(x,l)),F(lp)+x*x-lp*lp))
sig=lambda p:1/np.sqrt((1/p**2).sum(-1))
mx=-9;cnt=0
for a,b in((.4,.3),(1.,1.),(2.5,1.),(6.,5.)):
    tau=1/3;e=1/3
    while 4*a*(1-e)-(1+tau)*(1+e)**3<=0:e*=.9
    e/=2;kap=.05;l=max(150.,60/e*(a+b))
    for d in(2,3):
        for _ in range(400):
            s0=l*np.exp(rng.uniform(-.01,4));y=1+rng.choice([0,.01,.3,3,30.],d)*rng.random(d);p=s0*y*rng.choice([-1,1],d);s=sig(p)
            if s<l-2:continue
            x=abs(p);g=0 if s<=l else min(1,kap*np.log(s/l));Lam=s**-2;Y6=((s/x)**6).sum()
            lhs=0
            for i in range(d):
                for sg in(1,-1):
                    q=p-K[:,:d];q[:,i]+=sg;lhs+=r(sg*p[i],a,b)*(W@(phi(sig(q),l,kap)-phi(s,l,kap)))
            rhs=2*Lam*Y6*((g+2*kap)*(1+e)**3*(1+tau)-4*a*(1-e)*g);mx=max(mx,(lhs-rhs)/(Lam*Y6));cnt+=1
print(f"(B) drift of phi(sigma): {cnt} points, max (lhs-rhs)/(Lam*Y6) = {mx:.4f} (must be <= 0)")
# (C) M cosh l - 1 + 2(M-1) <= 1.5 l^2 on (0,1]
l=np.linspace(1e-3,1,4000);Ml=np.sinh(l)/l;print("(C) max of 2[M cosh l-1+2(M-1)]/l^2 =",round((2*(Ml*np.cosh(l)-1+2*(Ml-1))/l**2).max(),4),"(must be <= 3)")
# (D) resonant pair sum with a relative phase th between the standing waves of two axes (f symmetric, C2)
def f(p):x=p[...,0]**2+4.;y=p[...,1]**2+4.;return p[...,0]**2+p[...,1]**2-5/(1/x+1/y)
ft=lambda p:W@f(p-K[:,:2])
M,Gam,a=2.,1.,2.5;D=lambda p,n:(p@n+a)/M;e1,e2=np.eye(2)
for th in(0.,.1,np.pi/2):
    out=[]
    for s in(1e1,1e2,1e3,1e4):
        m=0
        for _ in range(40):
            MD=rng.uniform(-.2,.2);sg=rng.choice([-1,1]);nu,nv=e1,sg*e2;p=s*rng.choice([1,-1])*nu;p=p+(p@nu+1-MD)*nv;tot=0
            for x,y,ph in((nu,nv,th),(-nv,-nu,-th)):
                q=p+x-y;a1=ft(p+x)-f(p);a2=ft(q+y)-f(q);tot+=np.exp(1j*ph)*.25*(a1/(Gam/2-1j*D(p,x))+a2/(Gam/2+1j*D(q,y)))
            m=max(m,abs(tot))
        out.append((m*s*s,m*s))
    print(f"(D) phase {th:.3f}: s^2*|sum| =",[round(float(u),2) for u,_ in out]," |s|*|sum| =",[round(float(v),3) for _,v in out])
# (E) operator identity for the FULL generator, d=1, recoil law on the lattice k in {-1,0,1} (weights 1/6,2/3,1/6): one fibre is closed, so L*(ee+Y+Z gg) can be computed as a matrix
n=30;q0=.137;P=np.arange(-n,n+1)+q0;m=len(P);Om=.2;M,Gam,dl=2.,1.,-.7;S=np.eye(m,k=-1);I=np.eye(m);E=np.diag(P**2/2/M)
A=Om/2*(S+S.T);Dp=(P+1)**2/2/M-P**2/2/M-dl;Dm=(P-1)**2/2/M-P**2/2/M-dl
B=S@np.diag(Om/2/(Gam/2-1j*Dp))+S.T@np.diag(Om/2/(Gam/2-1j*Dm));BB=B.conj().T@B
De=P[:,None]**2/2/M-P[None,:]**2/2/M;qq=np.maximum(0,1-2*M*abs(De));Q=BB*qq
with np.errstate(divide='ignore',invalid='ignore'):Z1=np.where(De!=0,-BB*(1-qq)/(1j*np.where(De==0,1,De)),0)
Z=BB+Gam*Z1;ze=np.zeros((m,m));blk=lambda ee,eg,ge,gg:np.block([[ee,eg],[ge,gg]])
H=blk(E-dl*I,A,A,E)+0j;EE=lambda X:2/3*X+1/6*(S@X@S.T+S.T@X@S)
def Lst(X):
    gg=X[m:,m:];pe=blk(I,ze,ze,ze);return 1j*(H@X-X@H)+Gam*blk(EE(gg),ze,ze,ze)-Gam/2*(pe@X+X@pe)
X=blk(I,-1j*B,1j*B.conj().T,Z);V=blk(ze,A,A,ze);G=blk(ze,ze,ze,Z);R=Gam*blk(EE(Z)-I,ze,ze,Q)+blk(-(A@B.conj().T+B@A),ze,ze,ze)+1j*(V@G-G@V)
c=[i for i in range(2*m) if 5<i%m<m-6];print("(E) identity for L*X_h (h=1):",f"{abs((Lst(X)-R)[np.ix_(c,c)]).max():.1e}","  Z self-adjoint:",f"{abs(Z-Z.conj().T).max():.1e}")
print("RESULT done")

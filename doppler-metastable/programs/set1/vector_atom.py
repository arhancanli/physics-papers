# J=0 -> J=1 atom, d=2, beams on axis x polarised along y, beams on axis y polarised along x, arbitrary relative phase, dipole recoil N_jl.
# (1) matrix elements of the gg part of i[V,X1] against the formula of the text (same-axis pairs; cross-axis pairs with m_jl);
# (2) outward beam on the smallest coordinate: share of the total rate; (3) size of the cross-axis elements on the slabs, no phase cancellation;
# (4) weight identity: u = (g0 + K u)/2 gives (K-1)(psi+u) = u.
import numpy as np
rng=np.random.default_rng(8);M=2.;Gam=1.;a=2.5;b=M*Gam/2;Om=.3;th=.9
nus=[np.array(v) for v in((1,0),(-1,0),(0,1),(0,-1))];cc=[1,1,0,0];phs=[1,1,np.exp(1j*th),np.exp(1j*th)]
D=lambda p,nu:(p@nu+a)/M
f=lambda p:p[...,0]**2+p[...,1]**2-5/(1/(p[...,0]**2+4)+1/(p[...,1]**2+4))+.3*np.sin(p[...,0]*p[...,1]/9)**2
u,w=np.polynomial.legendre.leggauss(14);ph=2*np.pi*(np.arange(28)+.5)/28
KK=np.array([[np.sqrt(1-c*c)*np.cos(t),np.sqrt(1-c*c)*np.sin(t),c] for c in u for t in ph]);W0=np.repeat(w/2/28,28)
def nav(j,l,p): return sum(W0[i]*1.5*((j==l)-KK[i,j]*KK[i,l])*f(p-KK[i,:2]) for i in range(len(W0)))
print("normalisation N_xx, N_xy:",round(sum(W0*1.5*(1-KK[:,0]**2)),12),round(sum(W0*1.5*(-KK[:,0]*KK[:,1])),12),"tau along c:",round(sum(W0*1.5*(1-KK[:,0]**2)*KK[:,0]**2),6),"tau else:",round(sum(W0*1.5*(1-KK[:,0]**2)*KK[:,1]**2),6))
n=5;idx=[(i,j) for i in range(-n,n+1) for j in range(-n,n+1)];pos={v:k for k,v in enumerate(idx)};m=len(idx);err=0
for tr in range(4):
    q=rng.random(2);P=np.array(idx,float)+q;A=np.zeros((2,m,m),complex);U=A.copy();fv=f(P);NN=np.array([[nav(j,l,P) for l in (0,1)] for j in (0,1)])
    for c,(i,j) in enumerate(idx):
        for nu,jj,phx in zip(nus,cc,phs):
            t=(i+nu[0],j+nu[1])
            if t in pos:
                k=pos[t];den=Gam/2-1j*D(P[c],nu);A[jj,k,c]+=Om/2*phx
                for jt in (0,1):U[jt,k,c]+=-1j*Om/2*phx*(NN[jt,jj,k]-(fv[c] if jt==jj else 0))/den
    G=1j*sum(A[j].conj().T@U[j]-U[j].conj().T@A[j] for j in(0,1));ins=[k for k,v in enumerate(idx) if max(map(abs,v))<n-1];G2=np.zeros_like(G)
    for c in ins:
        for nu,ja,p1 in zip(nus,cc,phs):
            k=pos[tuple((np.array(idx[c])+nu).tolist())]
            for nv,jb,p2 in zip(nus,cc,phs):
                t=pos[tuple((np.array(idx[c])+nu-nv).tolist())];d1=Gam/2-1j*D(P[c],nu);d2=Gam/2+1j*D(P[t],nv);De=D(P[c],nu)-D(P[t],nv)
                if ja==jb:val=(NN[ja,ja,k]-fv[c])/d1+(NN[ja,ja,k]-fv[t])/d2
                else:val=NN[jb,ja,k]*(Gam-1j*De)/(d1*d2)
                G2[t,c]+=Om**2/4*p1*np.conj(p2)*val
    err=max(err,abs((G-G2)[np.ix_(ins,ins)]).max())
print("gg part of i[V,X1]: formula error",f"{err:.1e}")
best=9;r=lambda x:1/((x+a)**2+b*b)
for _ in range(20000):
    p=rng.normal(size=2)*10**rng.uniform(-1,3);z=abs(p).min();best=min(best,r(z)/sum(r(s*x) for x in p for s in(1,-1)))
print("outward beam on the smallest coordinate: min share of the rate",round(best,4))
for s in(10.,1e2,1e3):
    mx=0
    for _ in range(40):
        p=np.array([s,s+1-rng.uniform(-.2,.2)]);k=p+nus[0];mx=max(mx,s*s*abs(nav(0,1,k)*Gam/((Gam/2-1j*D(p,nus[0]))*(Gam/2+1j*D(k-nus[2],nus[2])))))
    print(f"|s|={s:g}: s^2 * cross-axis element <= {mx:.3f} (any phase)")
N=60;x=np.arange(-N,N+1)+.3;K=np.zeros((len(x),)*2)
for i,xi in enumerate(x):
    rp,rm=1/((xi+a)**2+b*b),1/((xi-a)**2+b*b)
    for s,rr in((1,rp),(-1,rm)):
        for kap,wk in((-1,1/6),(0,2/3),(1,1/6)):K[i,min(max(i+s-kap,0),2*N)]+=rr*wk/(rp+rm)
psi=np.maximum(abs(x)-20,0)**2;g0=(K@psi-psi);uu=np.linalg.solve(np.eye(len(x))-K/2,g0/2);print("weight identity error",f"{abs((K@(psi+uu)-(psi+uu))-uu).max():.1e}")
print("RESULT done")

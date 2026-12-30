# the fibres are shifted by half a step: q = 0 is exactly Bragg resonant (p = -1 <-> p = +1), a set of measure zero in the continuum
# FULL master equation of a two-level atom in a standing wave (both beams coherent, all coherences kept), d=1, no adiabatic elimination:
# fibres q=j/K, momenta p=q+n, density matrix blocks gg, ee, eg; RK4 in time.  Compared with the momentum jump process on the same grid.
# Usage: python3 full1d.py [Omega ...]   (default .8 .4 .2 .1; Omega = .1 needs 83333 steps, one to five minutes)
import numpy as np, sys, time
LIMIT=1500   # seconds for one value of Omega; a case that needs longer gives no result
def run(a,b,Om,K,n,T,dt):
    Gam=1.;M=2*b/Gam;delta=-(a-.5)/M
    nn=np.arange(-n,n+1);m=len(nn);q=(np.arange(K)+.5)/K;p=q[:,None]+nn[None,:]
    Eg=p*p/(2*M);Ee=Eg-delta
    w=np.ones(2*K+1);w[0]=w[-1]=.5;w/=w.sum()
    U=np.diag(np.ones(m-1),1)+np.diag(np.ones(m-1),-1)      # e^{ix}+e^{-ix}
    gg=np.zeros((K,m,m),complex);ee=gg.copy();eg=gg.copy()
    W0=np.exp(-p**2/6);W0/=W0.sum()
    for j in range(K):gg[j]=np.diag(W0[j])
    dgg=-1j*(Eg[:,:,None]-Eg[:,None,:]);dee=-1j*(Ee[:,:,None]-Ee[:,None,:])-Gam;deg=-1j*(Ee[:,:,None]-Eg[:,None,:])-Gam/2
    # emission: p -> p - kappa, kappa=l/K : (j,n) -> j-l = j' + K*shift
    maps=[(l,[( (j-l)%K,(j-l)//K) for j in range(K)]) for l in range(-K,K+1)]
    def em(r):
        o=np.zeros_like(r)
        for l,mp in maps:
            c=w[l+K]
            for j,(jj,s) in enumerate(mp):
                if s==0:o[jj]+=c*r[j]
                elif s>0:o[jj][s:,s:]+=c*r[j][:-s,:-s]
                else:o[jj][:s,:s]+=c*r[j][-s:,-s:]
        return o
    h=Om/2
    def F(gg,ee,eg):
        ge=eg.conj().transpose(0,2,1)
        A=U@gg;B=ee@U
        return dgg*gg-1j*h*(U@eg-ge@U)+Gam*em(ee), dee*ee-1j*h*(U@ge-eg@U), deg*eg-1j*h*(A-B)
    st=int(T/dt);y=[gg,ee,eg];t0=time.time()
    for k in range(st):
        k1=F(*y);k2=F(*[u+dt/2*v for u,v in zip(y,k1)]);k3=F(*[u+dt/2*v for u,v in zip(y,k2)]);k4=F(*[u+dt*v for u,v in zip(y,k3)])
        y=[u+dt/6*(a1+2*a2+2*a3+a4) for u,a1,a2,a3,a4 in zip(y,k1,k2,k3,k4)]
        if time.time()-t0>LIMIT:print("STOPPED: NO RESULT");return None
    Pg=np.einsum('jnn->jn',y[0]).real;Pe=np.einsum('jnn->jn',y[1]).real
    # jump process on the same truncated grid
    rp=1/((p+a)**2+b*b);rm=1/((p-a)**2+b*b);N=K*m;A=np.zeros((N,N));id=lambda j,i:i*K+j
    for i in range(m):
        for j in range(K):
            for r,s in((rp[j,i],K),(rm[j,i],-K)):
                for l in range(-K,K+1):
                    t=i*K+j+s-l
                    if 0<=t<N:A[t,i*K+j]+=r*w[l+K];A[i*K+j,i*K+j]-=r*w[l+K]
    v=np.linalg.svd(A)[2][-1];v=v/v.sum();pf=np.array([q[k%K]+nn[k//K] for k in range(N)])
    x=p.ravel();tot=Pg+Pe
    lin=tot.T.ravel()
    print(f"a={a} b={b} Omega={Om} trace={tot.sum():.6f} excited={Pe.sum():.5f}  <p2> full={ (tot*p*p).sum():.4f} jump={(v*pf*pf).sum():.4f}  L1 distance={abs(lin-v).sum():.4f}  sec={time.time()-t0:.0f}",flush=True)
for Om in([float(v) for v in sys.argv[1:]] or [.8,.4,.2,.1]):
    run(2.5,1.,Om,4,11,700 if Om>.3 else (1500 if Om>.15 else 5000),.06)
print("RESULT done")

# Numerical test, not part of the proof (about five minutes): Monte Carlo for the integer model (4.2): n = curl of an integer dual 1-form a; weight exp(-s|nu|^2/2 - s'|N|^2/2).
# nu <-> F_ij (spatial), N <-> F_0i. Prediction: <|F_31(k,q)|^2>/Vol = lam/(s lam + s' Q) up to a factor in [1-eps,1].
import numpy as np, time
def run(s,sp,L=6,M=12,sw=6000,th=800,seed=1):
    rng=np.random.default_rng(seed); sh=(M,L,L,L); a=np.zeros((4,)+sh,dtype=np.int64)
    A=np.full((4,4),s); A[0,:]=sp; A[:,0]=sp
    grid=np.indices(sh); d=np.arange(-6,7)
    def F(m,n): return np.roll(a[n],-1,m)-a[n]-np.roll(a[m],-1,n)+a[m]
    res=[]; x1=np.exp(-2j*np.pi*np.arange(L)/L)
    for t in range(sw):
        for m in range(4):
            par=sum(grid[n] for n in range(4) if n!=m)%2
            for p in (0,1):
                S1=0; S0=0
                for n in range(4):
                    if n==m: continue
                    f=F(n,m)                      # a_m enters F(n,m)(x) with -1 and F(n,m)(x-n) with +1
                    S1=S1+A[m,n]*(np.roll(f,1,n)-f); S0+=2*A[m,n]
                mu=-S1/S0; c=np.rint(mu)
                cand=c[...,None]+d; lw=-.5*S0*(cand-mu[...,None])**2+rng.gumbel(size=sh+(13,))
                pick=np.take_along_axis(cand,lw.argmax(-1)[...,None],-1)[...,0]
                a[m]+=np.where(par==p,pick,0).astype(np.int64)
        if t>=th:
            f=F(3,1).sum(axis=(2,3))@x1; f2=F(1,2).sum(axis=(2,3))@x1
            fq=np.fft.fft(f); f2q=np.fft.fft(f2); res.append((abs(fq[:4])**2+abs(f2q[:4])**2)/2/(M*L**3))
    res=np.array(res); nb=20; b=res[:len(res)//nb*nb].reshape(nb,-1,4).mean(1); m=b.mean(0); e=b.std(0)/np.sqrt(nb-1)
    lam=2-2*np.cos(2*np.pi/L); Q=2-2*np.cos(2*np.pi*np.arange(4)/M); g=lam/(s*lam+sp*Q)
    print("s=%.3f s'=%.2f L=%d M=%d: ratio to Gaussian at q=0..3: "%(s,sp,L,M)," ".join("%.3f(%.3f)"%x for x in zip(m/g,e/g)),flush=True)
t0=time.time()
run(.025,.4); run(.025,.4,seed=2); run(.4,.4); run(.025,3.0); run(3.0,3.0)
print("RESULT integer_model_mc: done, %.0f s"%(time.time()-t0))

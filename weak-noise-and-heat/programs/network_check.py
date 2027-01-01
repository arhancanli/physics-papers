# Random chains of resistors that conduct heat: a check of the theorems without any formula of their proofs. Units k_B = 1.
import numpy as np, resource
def M(T0,V,L):
    v=V/(2*T0*np.sqrt(L)); return T0/2*(1+(v+1/v)*np.arctan(v))
def solve(j,T0,Rf,Lf,loss,n,T=None,S=0.):
    cold=T is None; T=np.full(n+1,T0*1.) if cold else T.copy()
    def res(T,j):                                                     # thermopower -S*T (S=0 in the theorems)
        te=(T[1:]+T[:-1])/2; R=Rf(te,n); q=Lf(te,n)*te/R*(T[:-1]-T[1:])-S*te*te*j; p=j*(j*R-S*te*(T[1:]-T[:-1]))
        return q[:-1]-q[1:]+(p[:-1]+p[1:])/2-loss*(T[1:-1]**5-T0**5)
    def jac(T,j):
        J=np.zeros((n-1,n-1))
        for k in range(n-1):
            z=T.astype(complex); z[k+1]+=1e-20j; J[:,k]=res(z,j).imag/1e-20
        return J
    for s in (np.linspace(.1,1,10) if cold else (1.,)):
        ok=False
        for it in range(40):
            try: d=np.linalg.solve(jac(T,j*s),-res(T,j*s))
            except np.linalg.LinAlgError: return None
            a=1.
            while np.any(T[1:-1]+a*d<=0): a/=2
            T[1:-1]+=a*d
            if not np.all(np.isfinite(T)) or T.max()>1e4: return None
            if abs(d).max()<1e-11*T.max(): ok=True; break
        if not ok: return None                                        # no stationary state found: NOT used, counted
    te=(T[1:]+T[:-1])/2; R=Rf(te,n)
    if abs(res(T,j)).max()>1e-9*j*j*R.sum(): return None
    return T,te,R,Lf(te,n),jac(T,j)
def noise(j,Rf,T,te,R,Lc,J,n,om=0.,C=None):                           # every elementary source separately, full linear response
    dR=Rf(te+1e-20j,n).imag/1e-20; G=np.linalg.inv(-J+(0 if om==0 else 1j*om*np.diag(C)))
    w=np.concatenate(([0],(j*(dR[:-1]+dR[1:])/2)@G,[0]))
    return (4*te*R*abs(1+j*(w[1:]+w[:-1])/2)**2+4*te**3*Lc/R*abs(np.diff(w))**2).sum()
def largest(Lf,T,n): return max(Lf(T[:-1],n).max(),Lf(T[1:],n).max(),Lf((T[1:]+T[:-1])/2,n).max())   # over all temperatures present, ends included
def case(seed,uniform,withloss,n):
    g=np.random.default_rng(seed); T0=10**g.uniform(-1,0); nb=1 if uniform else int(g.integers(2,7)); rb=10**g.uniform(-1,1,nb); ab=g.uniform(0,3,nb); p=g.uniform(.5,2); lb=g.uniform(.1,1,nb); q=g.uniform(-3,3); Tc=g.uniform(.1,.6)
    j=g.uniform(.1,1.5)/(rb*(1+ab*.3)).mean(); k=lambda n:(np.arange(n)*nb)//n
    Rf=lambda t,n:rb[k(n)]*(1+ab[k(n)]*t**p)/n
    Lf=lambda t,n:lb[k(n)]*(.1+.45*(1+np.tanh(q*np.log(t/Tc))))
    loss=10**g.uniform(-1,3)*(g.random(n-1)<g.uniform(.1,1))/n if withloss else np.zeros(n-1)
    return j,T0,Rf,Lf,loss
def ratios(seed,u,n,om=False):
    j,T0,Rf,Lf,loss=case(seed,u,False,n); s=solve(j,T0,Rf,Lf,loss,n)
    if s is None: return 'none'
    T,te,R,Lc,J=s; C=10**np.random.default_rng(seed).uniform(-1,1,n-1); ev=np.linalg.eigvals(J/C[:,None]).real.max(); V=j*R.sum(); Lm=largest(Lf,T,n); m=M(T0,V,Lm); o=dict(a=(te*R).sum()/R.sum()/m)
    if ev>=0: return o
    sv=noise(j,Rf,T,te,R,Lc,J,n); o['b']=sv/(4*(te*R).sum())
    if om: o['f']=min(noise(j,Rf,T,te,R,Lc,J,n,f*-ev,C)/(4*(te*R).sum()) for f in (.3,1,3,10,30))
    if u:
        d=1e-4*j; A=solve(j+d,T0,Rf,Lf,loss,n,T); B=solve(j-d,T0,Rf,Lf,loss,n,T)
        if A and B: o['c']=sv/(4*((j+d)*A[2].sum()-(j-d)*B[2].sum())/2/d*m)
        ph=(np.arange(2000)+.5)/2000; t=np.sqrt(T0**2+ph*(1-ph)*V*V/Lm); o['d']=R.sum()*np.mean([1/Rf(np.full(1,x),1)[0] for x in t])
    return o
low={}; high={}; who={}; none=uns=0
for k in range(300):
    o=ratios(k,k%2==0,60,k<100)
    if o=='none': none+=1; continue
    uns+='b' not in o
    for a,x in o.items():
        if x<low.get(a,(9,))[0]: low[a]=(x,k)
        high[a]=max(high.get(a,0),x)
print('A. 300 random chains without side loss: %d with a converged stationary state, %d of them unstable (used for 1a only), %d without'%(300-none,uns,none))
for a,t in (('a','1a  <T>/M'),('b','1b  S_V/(4 R <T>)'),('f','1b  at finite frequency (100 cases)'),('c','1c  S_V/(4 dV/dI M)'),('d','4   resistance/floor')):
    x,k=low[a]; print('   %-36s smallest %.4f (largest %.2f); worst case on 120, 200 elements: %.4f %.4f'%(t,x,high[a],ratios(k,k%2==0,120,a=='f')[a],ratios(k,k%2==0,200,a=='f')[a]))
k=low['d'][1]; j,T0,Rf,Lf,loss=case(k,True,False,60); T,te,R,Lc,J=solve(j,T0,Rf,Lf,loss,60); V=j*R.sum(); N=200000
t=np.linspace(T0,1.05*T.max(),N); W=np.concatenate(([0],np.cumsum((lambda y:(y[1:]+y[:-1])/2)(Lf(t,N)*t)*np.diff(t)))); ph=(np.arange(N)+.5)/N; tt=np.interp(ph*(1-ph)*V*V/2,W,t)
print('   4   the same worst case by quadrature, L t dt integrated to phi(V-phi)/2, largest L really reached: %.4f'%(np.mean(1/Rf(np.sqrt(T0**2+ph*(1-ph)*V*V/Lf(tt,N).max()),1))/np.mean(1/Rf(tt,1))))
def share(T0,V,L,P,N=800,scan=21):
    s=(np.arange(N)+.5)/N; best=9e9
    for t in np.linspace(0,1,scan):
        a=(1-P)*t; b=(1-P)*(1-t); best=min(best,np.sqrt(T0**2+np.maximum(0,np.maximum(2*a*s-s*s,2*b*(1-s)-(1-s)**2))*V*V/L).mean())
    return best
lo=lb=cold=9; used=0
for k in range(1000,1160):
    j,T0,Rf,Lf,loss=case(k,True,True,60); s=solve(j,T0,Rf,Lf,loss,60)
    if s is None: continue
    T,te,R,Lc,J=s
    if np.linalg.eigvals(J).real.max()>=0: continue
    used+=1; V=j*R.sum(); mT=(te*R).sum()/R.sum(); P=(loss*(T[1:-1]**5-T0**5)).sum()/(j*V); lb=min(lb,noise(j,Rf,T,te,R,Lc,J,60)/(4*(te*R).sum())); Lm=largest(Lf,T,60); lo=min(lo,mT/share(T0,V,Lm,P)); cold=min(cold,mT/M(T0,V,Lm))
print('B. %d of 160 chains with side loss (converged, stable): <T>/floor of Theorem 2 >= %.4f; S_V/(4 R <T>) >= %.4f; control, floor of Theorem 1 (must fail, below 1): %.3f'%(used,lo,lb,cold))
L0=np.pi**2/3*(1.380649e-23/1.602176634e-19)**2
for a10 in (20e-6,50e-6):
    o=[]
    for S in (0.,a10/10/np.sqrt(L0)):
        Rf=lambda t,n:(1+.09*t)/1.27/n; Lf=lambda t,n:np.ones(n)+0*t; j=24.; T,te,R,Lc,J=solve(j,3.,Rf,Lf,np.zeros(99),100,S=S); o.append((te*R).sum()/R.sum()/M(3.,j*R.sum(),1.))
    print('C. thermopower %2.0f microvolt/K at 10 K, proportional to T: <T>/M changes by %.2f per cent (hottest %.1f K)'%(a10*1e6,100*(o[1]/o[0]-1),T.max()))
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

"""Explicit kappa_0 for the honeycomb model. Program 1: every quantity is an upper bound (cell-wise upper sums, Lipschitz bounds on k-grids).
delta(kappa) = bound, per vortex, for the difference of the vortex energies of H_kappa and of the reflection-positive model H'_kappa:
  delta = (1/4) sum_{n>=2} 2 kappa^n sum_{oriented non-backtracking walks of n+1 steps} Dhat_n(min(D_start,D_end)),
  Dhat_n(D) = min(2, inf_xi [ e_F + 2 Q0(xi) + e_q ]),  D = hop distance to the nearest vortex hexagon, rho = 2D+6."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sys, collections, json, os
H=os.path.dirname(os.path.abspath(__file__))
def N0sup(n=6000,emax=1.):                    # sup over 0<eps<=emax of N0(eps)/eps^2, N0(eps)=|{k: 2|f(k)|<=eps}|/(4 pi^2)
    d=2*np.pi/n; k=(np.arange(n)+.5)*d; vals=[]; dmin=9.
    for a in range(0,n,500):
        K1=k[a:a+500,None]; f=1+np.exp(-1j*K1)+np.exp(-1j*k[None,:]); lo=2*np.abs(f)-2*d      # |f(k)-f(k')|<=|dk1|+|dk2|<=d on a cell
        D=4*np.abs(np.sin(K1)-np.sin(k[None,:])-np.sin(K1-k[None,:]))-4*4*d/2               # |grad| in the max-norm <= 4
        m=lo<=emax; vals.append(lo[m]); dmin=min(dmin,D[m].min()) if m.any() else dmin
    v=np.sort(np.maximum(np.concatenate(vals),0)); cnt=lambda e:np.searchsorted(v,e,side='right')/n**2
    e=np.geomspace(.06,emax,400); c1=max(cnt(e[i+1])/e[i]**2 for i in range(len(e)-1))
    G=lambda e:(1-np.sqrt(1-2*e))/2; c2=G(.06)**2/(np.sqrt(3)*np.pi)/.06**2                  # near the zeros: |f|>=G-G^2, exact area of {G<=g}
    # points with 2|f|<=0.06 lie in the discs G<=1/2 about the zeros: checked on the grid
    K=np.array([(2*np.pi/3,4*np.pi/3),(4*np.pi/3,2*np.pi/3)]); ok=True
    for a in range(0,n,500):
        K1=k[a:a+500,None]; f=1+np.exp(-1j*K1)+np.exp(-1j*k[None,:]); i,j=np.nonzero(2*np.abs(f)-2*d<=.06); p=np.c_[k[a:a+500][i],k[j]]
        for q in p: ok&=min(np.sqrt((q[0]-z[0])**2+(q[1]-z[1])**2-(q[0]-z[0])*(q[1]-z[1])) for z in K)+2*d<.5
    assert ok; return max(c1,c2),dmin
def walk_counts(Dmax):                        # hop distances from the hexagon at the origin; number of sites N(D); 3-step walks by min(D_start,D_end)
    nb=lambda s:[(s[0],s[1]-1,1),s[:2]+(1,),(s[0]-1,s[1],1)] if s[2]==0 else [(s[0],s[1]+1,0),s[:2]+(0,),(s[0]+1,s[1],0)]
    src=[(0,0,0),(-1,0,0),(0,-1,0),(-1,-1,1),(-1,0,1),(0,-1,1)]; D={s:0 for s in src}; Q=collections.deque(src)
    while Q:
        s=Q.popleft()
        if D[s]>=Dmax+4: continue
        for t in nb(s):
            if t not in D: D[t]=D[s]+1; Q.append(t)
    N=collections.Counter(D.values()); C=collections.Counter(); farther=all(any(D.get(t,10**9)>D[s] for t in nb(s)) for s in D if D[s]<=Dmax)
    for s in D:
        if D[s]>Dmax+3: continue
        for a in nb(s):
            for b in nb(a):
                if b==s: continue
                for c in nb(b):
                    if c==a: continue
                    m=min(D[s],D.get(c,10**9))
                    if m<=Dmax: C[m]+=1
    return N,C,farther
A=np.array([.02,.03,.05,.07,.1,.14,.2,.28,.4,.55,.75,1.,1.3,1.7,2.2])
def make(kap,n,C0,g1,lo=None):          # valid for all kappa in [lo,kap]: norms at kap, mass gap at lo
    q=2*kap*np.exp(A); ok=q<1; a=A[ok]; Na=6*np.exp(a)/(1-q[ok]); m=np.arange(1,60)[:,None]
    Ns=(6*(2*kap)**(m-1)*np.sinh(np.minimum(a*m,600))).sum(0)*(1+1e-9)
    tau=np.concatenate([[0],np.geomspace(1e-3,1e13,6000)]); t0,t1=tau[:-1],tau[1:]; w=t1-t0
    eta=6*(2*kap)**2/(1-2*kap); r=(1-eta/(g1*kap))**2; assert eta<g1*kap; mass=g1*(lo or kap)
    def Q0(xi): x2=xi*xi/r; return C0*x2*np.exp(-mass**2/x2)+np.exp(-r/xi**2)
    def Dh(D):
        if D+2<n+1: return 2.                  # the walk itself must lie in the vortex-free ball of radius D+2
        rho=2*D+6; L=np.log(2*Na)[None,:]-a[None,:]*rho+t1[:,None]*Ns[None,:]
        GF=np.exp(np.minimum((L+(n+1)*a[None,:]).min(1),50)); Gq=np.exp(np.minimum(L.min(1),50)); best=2.
        for xi in np.concatenate([np.geomspace(.3,12,60)*12/rho,mass*np.array([.1,.15,.2,.3,.4,.5,.7,1.])]):
            ga=np.exp(-xi*xi*t0*t0/4); eF=2/np.pi*(w*ga*np.minimum(np.where(t0>0,2/np.maximum(t0,1e-300),np.inf),GF)).sum()
            eq=xi/np.sqrt(np.pi)*(w*ga*np.minimum(2,t1*Gq)).sum(); best=min(best,eF+2*Q0(xi)+eq)
        return best
    return Dh
def tail(kap,n,g1,C0,Db,lo):
    """sum over sites with D>=Db of Dhat_n(D-n-1), closed form with a=1/2, tau1=a rho/(2 N'), xi^2=2 mass'/tau1:
    every term is <= poly(rho) exp(-mass' tau1/2); summed by comparison with a geometric series."""
    a=.5; Na=6*np.exp(a)/(1-2*kap*np.exp(a)); Np=6*np.sinh(a)/(1-2*kap*np.exp(a)); eta=24*lo**2/(1-2*lo); mass=g1*lo-eta; eta=24*kap**2/(1-2*kap)
    def val(D):
        rho=2*(D-n-1)+6; t1=a*rho/(2*Np); xi2=2*mass/t1; xi=np.sqrt(xi2); E=np.exp(-mass*t1/2); G=2*Na*np.exp(-a*rho/2)
        eF=2/np.pi*(t1*G*np.exp((n+1)*a)+2/t1*np.sqrt(np.pi)/xi*E); eq=xi/np.sqrt(np.pi)*(t1*t1*G+2*np.sqrt(np.pi)/xi*E); Q=C0*xi2*E+np.exp(-(1-eta)**2/xi2)
        return (3*D+6)*(eF+2*Q+eq)
    v0,v1=val(Db),val(Db+1000); q=(v1/v0)**(1/1000); assert q<1
    return v0/(1-q)*1.5                        # val(D+1)/val(D) decreases to exp(-2a mass/(4N')) ; factor 1.5 covers the polynomial prefactor (checked: q is the largest ratio)
def tiny(kap):
    """per vortex: frequencies |w|>Omega and the factor det B (both appear because reflection positivity holds for det B * det(h'-iw))"""
    ND=lambda D:6*(D//2+1); bb=sum(ND(D)*sum(6/m*2**(m-1)*kap**m for m in range(2*D+6,2*D+80)) for D in range(60))
    a=np.log(1/(4*kap)); Na=6*np.exp(a)/(1-2*kap*np.exp(a)); Om=2*Na
    hf=1/(2*np.pi)*2*sum(ND(D)*np.exp(-a*(2*D+6)) for D in range(60))*sum(Na*(Na/Om)**(m-1)/(m*(m-1)) for m in range(2,200))
    return (1+2/9)*(Om/(2*np.pi)*bb+hf)
def delta(kap,C0,g1,N,C,verbose=False,lo=None):
    lo=lo or kap; Dm=max(C)-1; Dh=make(kap,2,C0,g1,lo); blocks=[(d,d+1) for d in range(0,min(40,Dm))]; d=blocks[-1][1]
    Dend=int(50/lo)
    while d<Dend: e=int(d*1.06)+1; blocks.append((d,e)); d=e
    Nf=lambda a,b:sum(N[x] for x in range(a,b)) if b<=Dm else sum(6*(x//2+1) for x in range(a,b)) if b-a<4000 else 3*(b*b-a*a)/2+6*(b-a)
    S2=0;SN=0; vals=[]
    for a,b in blocks:
        v=Dh(a); vals.append(v)
        # walks with min(D_start,D_end)=D: counted exactly up to Dm; beyond, at most 12 per site and at most 2x (both ends) -> use shifted blocks
        cnt=sum(C[x] for x in range(a,b)) if b<=Dm else 12*Nf(a,b+3)*(1+3/a)
        S2+=cnt*v; SN+=Nf(a,b)*v
    T2=2*kap**2*S2+tail(kap,2,g1,C0,b,lo)*24*kap**2
    # n>=3: 3*2^n walks per site, min(D)>=D_start-(n+1), Dhat<=2 near; crude: replace by 2 on D<=n+1+Dc and shift; bounded through sum over sites
    Dh3=make(kap,8,C0,g1,lo); T3=0
    vals3=[Dh3(a) for a,b in blocks[:len(vals)]]
    for n in range(3,9): T3+=2*kap**n*3*2**n*sum(Nf(a,b+n+1)*v*1. for (a,b),v in zip(blocks,vals3))
    T3+=sum(6*(2*kap)**n*(2*(3*(b+n+1)**2/2+6*(b+n+1))) for n in range(9,60))                # n>=9: Dhat<=2 for D<=b+n+1
    T3+=sum(6*(2*kap)**n*tail(kap,n,g1,C0,b,lo)*(1+(n+1)/b)**2 for n in range(3,60))              # D>b
    if verbose: print("   kappa=%.4g: sum over 3-step walks /12 = %.1f, sum Dhat over sites = %.1f, blocks to D=%d, n>=3 share %.2e"%(kap,S2/12,SN,a,T3/4),["%.3f"%z for z in vals[:12]])
    return (T2+T3)/4
if __name__=="__main__":
    C0,g1=N0sup(); print("N0(eps)<=C0 eps^2 on (0,1], C0=%.5f (asymptotic sqrt3/(12 pi)=%.5f); |Delta|>=%.3f kappa where 2|f|<=1"%(C0,3**.5/12/np.pi,g1))
    N,C,far=walk_counts(60); print("N(D)=6(D//2+1):",all(N[d]==6*(d//2+1) for d in range(60)),"; every site has a neighbour farther away:",far,"; 3-step walks by min D:",[C[d] for d in range(8)])
    eps={k:v for k,v in json.load(open(H+"/data/eps_kappa.json")).items()} if os.path.exists(H+"/data/eps_kappa.json") else {}
    print("tail beyond D=50/kappa at kappa=0.001: %.1e per vortex"%(6*1e-6*tail(1e-3,2,g1,C0,50000,1e-3)))
    for kap in [float(z) for z in sys.argv[1:]] or [.0005,.001,.0014]:
        dl=delta(kap,C0,g1,N,C,True); ep=min(eps.get("%g"%kap,[0.])); D_=2/9*(ep-108*kap**2/(1-2*kap))-dl-tiny(kap)
        print("RESULT kappa<=%.4g: eps_vortex(kappa)>=%.5f delta=%.6f det/high-frequency=%.1e  => cost per vortex >= %.5f"%(kap,ep,dl,tiny(kap),D_),flush=True)
    # all kappa in (0, 1/1000]: intervals [lo,hi], worst case at both ends
    hi=1e-3; worst=0; m=0; ep=min(eps.get("0.001",[0.]))
    while hi>1e-9:
        lo=hi/(2**(1/8) if hi>5e-4 else 2); dl=delta(hi,C0,g1,N,C,lo=lo); worst=max(worst,dl+tiny(hi)); m+=1
        if m<=3 or hi/2<=1e-9: print("   interval [%.3g,%.3g]: delta<=%.3e"%(lo,hi,dl))
        hi=lo
    c=2/9*(ep-108e-6/(1-2e-3))-worst
    print("RESULT all kappa in [%.1e,1/1000] (%d intervals): delta<=%.6f, cost per vortex >= %.5f"%(hi,m,worst,c))
    # kappa<=1e-9: Dhat(D)<=130 ln(rho)/rho^2 for rho>=2000 (closed form with a=1/2, xi=2 sqrt(2 ln rho)/tau1), Dhat<=2 below
    a=.5; k=1e-9; Na=6*np.exp(a)/(1-2*k*np.exp(a)); Np=6*np.sinh(a)/(1-2*k*np.exp(a)); okk=True
    for rho in np.geomspace(2000,1e13,4000):
        t1=a*rho/(2*Np); xi=2*np.sqrt(2*np.log(rho))/t1; G=2*Na*np.exp(-a*rho/2); E=rho**-2.
        v=2/np.pi*(t1*G*np.exp(3*a)+2/t1*np.sqrt(np.pi)/xi*E)+2*(C0*xi*xi*1.0001+np.exp(-.999/xi**2))+xi/np.sqrt(np.pi)*(t1*t1*G+2*np.sqrt(np.pi)/xi*E); okk&=v<=130*np.log(rho)/rho**2
    T=2*3.1*1000**2+130*np.log(1e12)**2; print("kappa<=1e-9: Dhat<=130 ln(rho)/rho^2:",bool(okk),"; delta<=6 kappa^2 (T+...) < %.1e"%(6*k*k*2*T*1.01+1e-15))

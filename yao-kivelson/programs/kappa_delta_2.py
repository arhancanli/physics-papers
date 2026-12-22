"""Second program: rigorous upper bound for delta(kappa), every ingredient derived anew, final evaluation in ball arithmetic (python-flint arb)."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, math, sys, collections; from flint import arb, ctx; from scipy.special import exp1, erfc; ctx.prec=80
A_=lambda z:arb(float(z)); up=lambda b:float((b.abs_upper()))*(1+1e-15)
# --- C0: |{2|f|<=e}|/(4pi^2) = e^2/(8 pi) * mean over the disc |w-1|<=e/2 of g(|w|), g(r)=1/(r sqrt(1-r^2/4)) (change of variables k->f, Jacobian |sin(k1-k2)|);
# g=sum c_n r^(2n-1), c_n>=0, is subharmonic, so the mean increases with e and the sup over e<=1 is at e=1.
def C0():
    nr,na=1000,1000; r=(np.arange(nr)+.5)/nr*.5; t=(np.arange(na)+.5)/na*math.pi; R,T=np.meshgrid(r,t); w=np.sqrt(1+R*R+2*R*np.cos(T)); g=1/(w*np.sqrt(1-w*w/4)); return (g*R).sum()/R.sum()/(8*math.pi)
c0=C0()
def dmin(n=4000):
    d=2*math.pi/n; k=(np.arange(n)+.5)*d; m=99
    for a in range(0,n,500):
        K=k[a:a+500,None]; f=np.abs(1+np.exp(-1j*K)+np.exp(-1j*k)); D=4*np.abs(np.sin(K)-np.sin(k)-np.sin(K-k)); s=2*f-2*d<=1; m=min(m,D[s].min()-8*d if s.any() else m)
    return m
g1=dmin(); print("C0=%.6f (doc 0.0499); |Delta|/kappa >= %.4f where 2|f|<=1 (doc 9)"%(c0,g1)); assert c0<.0499 and g1>9; C0_=.0481; G1=9.2
def counts(DM):
    nb=lambda s:[(s[0],s[1]-1,1),(s[0]-1,s[1],1),(s[0],s[1],1)] if s[2]==0 else [(s[0],s[1]+1,0),(s[0]+1,s[1],0),(s[0],s[1],0)]
    src=[(0,0,0),(-1,0,0),(0,-1,0),(-1,0,1),(-1,-1,1),(0,-1,1)]; D={s:0 for s in src}; Q=collections.deque(src)
    while Q:
        s=Q.popleft()
        if D[s]<DM+5:
            for t in nb(s):
                if t not in D: D[t]=D[s]+1; Q.append(t)
    N=collections.Counter(D.values()); C=collections.Counter()
    for s,d in D.items():
        if d<=DM+3:
            for a in nb(s):
                for b in nb(a):
                    if b!=s:
                        for c in nb(b):
                            if c!=a: C[min(d,D.get(c,10**9))]+=1
    return N,C
DM=240; Ns,Cw=counts(DM); assert all(Ns[d]==6*(d//2+1) for d in range(DM)); print("N(D)=6(floor(D/2)+1) for D<%d; 3-step walks by min D:"%DM,[Cw[d] for d in range(8)],"ratio C/N at 100: %.3f"%(Cw[100]/Ns[100]))
def sumN(a,b):                                    # exact sum of 6(D//2+1), a<=D<b
    h=lambda n:6*(n+(n//2)*((n-1)//2)); return h(b)-h(a)      # sum_{D<n} D//2 = floor(n/2)*floor((n-1)/2)
assert all(sumN(a,b)==sum(6*(x//2+1) for x in range(a,b)) for a in range(0,9) for b in range(a,30))
Agrid=np.array([.01,.015,.02,.03,.045,.07,.1,.15,.2,.3,.4,.5,.65,.8,1.,1.25,1.5,1.8,2.2,2.6]); NP=64
class Dhat:
    """valid for all kappa' in [lo,hi]; n: walks of n+1 steps. Returns an upper bound of Delta at smaller end distance D."""
    def __init__(s,lo,hi,n):
        s.hi,s.n=hi,n; a=Agrid[2*hi*np.exp(Agrid)<.7]; s.a=a; s.Na=6*np.exp(a)/(1-2*hi*np.exp(a)); s.Np=3*(np.exp(a)/(1-2*hi*np.exp(a))-np.exp(-a)/(1-2*hi*np.exp(-a)))
        s.eta=24*hi**2/(1-2*hi); s.rr=(1-s.eta/(G1*hi))**2; s.m=G1*lo
    def __call__(s,D):
        if D+2<s.n+1: return 2.
        rho=2*D+6; a=s.a; lGq=np.log(2*s.Na)-a*rho; lGF=lGq+(s.n+1)*a
        def cut(lG):                              # largest t with t G e^{tN'} <= 2 (float; any t is allowed in the bound)
            u,v=np.full(len(a),-60.),np.full(len(a),60.)          # bisection in log t for log t + lG + N' t = log 2
            for _ in range(70): w=(u+v)/2; z=w+lG+s.Np*np.exp(np.minimum(w,50))>math.log(2); v=np.where(z,w,v); u=np.where(z,u,w)
            t=np.exp(u)
            return t
        tF,tq=cut(lGF),cut(lGq); xi=np.concatenate([np.geomspace(.5,300,70)/rho,s.m*np.geomspace(.03,1.5,40)])[:,None]
        # float estimate: first integrals about gamma(t*) * 2/(t* N')
        gam=lambda t:np.exp(-(xi*t)**2/4)
        eF=2/np.pi*(gam(tF*.8)*2/(tF*s.Np)*(1-np.exp(-tF*s.Np))+exp1((xi*tF)**2/4)); eq=xi/math.sqrt(math.pi)*gam(tq*.8)*2/s.Np*(1-np.exp(-tq*s.Np))+2*erfc(xi*tq/2); X2=xi**2/s.rr; Q=C0_*X2*np.exp(-s.m**2/X2)+np.exp(-1/X2)
        tot=eF+2*Q+eq; r=2.
        for q in np.argsort(tot,axis=None)[:3]: i,j=np.unravel_index(q,tot.shape); r=min(r,s.rig(rho,float(xi[i,0]),float(a[j]),float(tF[j]),float(tq[j])))
        return r
    def rig(s,rho,xi,a,tF,tq):
        hi,n=A_(s.hi),s.n; a=A_(a); xi=A_(xi); e=a.exp(); Na=6*e/(1-2*hi*e); Np=3*(e/(1-2*hi*e)-1/e/(1-2*hi/e)); lG=(2*Na).log()-a*rho; pi=arb.pi()
        def I(lg,t,q):                            # int_0^t G e^{uN'} gamma(u) (u if q) du, cells: increasing part exact, gamma at the left end
            T=[arb(0)]+[A_(t)*(1-A_(2.)**(-k/4)) for k in range(1,NP)]+[A_(t)]; S=arb(0)
            for u,v in zip(T[:-1],T[1:]): S+=(-(xi*u)**2/4).exp()*((lg+v*Np).exp()-(lg+u*Np).exp())/Np*(v if q else 1)
            return S
        x2=(xi*A_(tF))**2/4; E1=x2.expint(1) if hasattr(x2,'expint') else None
        if E1 is None or not E1.is_finite(): E1=(-x2).exp()/x2
        eF=2/pi*(I(lG+(n+1)*a,tF,0)+E1); eq=xi/pi.sqrt()*I(lG,tq,1)+2*(xi*A_(tq)/2).erfc()
        eta=24*hi**2/(1-2*hi); X2=xi**2/(1-eta/(arb("9.2")*hi))**2; Q=arb("0.0481")*X2*(-A_(s.m)**2/X2).exp()+(-1/X2).exp(); return up(eF+2*Q+eq)
class Env(Dhat):
    def __init__(s,lo,hi,n):
        Dhat.__init__(s,lo,hi,n); r=1.012; s.Te=2e4/s.m; T=np.concatenate([[0.],np.geomspace(1e-2,s.Te,int(math.log(s.Te/1e-2)/math.log(r)))]); s.t0,s.t1=T[:-1],T[1:]; s.w=s.t1-s.t0; s.lt=np.concatenate([[1e300],2*np.log(s.t1[1:]/s.t0[1:])]); s.Nt=s.t1[:,None]*s.Np[None]
    def __call__(s,D):
        if D+2<s.n+1: return 2.
        rho=2*D+6; L=(np.log(2*s.Na)-s.a*rho)[None]+s.Nt; GF=np.exp(np.minimum((L+(s.n+1)*s.a).min(1),60)); Gq=np.exp(np.minimum(L.min(1),60)); eFc=np.minimum(s.lt,s.w*GF); eqc=s.w*np.minimum(2,s.t1*Gq)
        xi=np.concatenate([np.geomspace(1.5,300,45)/rho,s.m*np.geomspace(.05,1.2,25)]); g=np.exp(-np.minimum((xi[:,None]*s.t0)**2/4,700)); X2=xi**2/s.rr
        Q=C0_*X2*np.exp(-s.m**2/X2)+np.exp(-1/X2); tail=2/np.pi*exp1((xi*s.Te)**2/4)+2*erfc(xi*s.Te/2)      # beyond the last cell
        return min(2.,float((2/np.pi*(g@eFc)+2*Q+xi/math.sqrt(math.pi)*(g@eqc)+tail).min())*(1+1e-9))
def delta(lo,hi,verbose=False,cls=Env):
    H2=cls(lo,hi,2); S=0.; Dend=60/lo; D=0; first=[]; near=0
    while True:
        b=D+1 if D<100 else int(D*1.01)+1; v=H2(D); cnt=sum(Cw[x] for x in range(D,b)) if b<=DM-3 else 12*sumN(D,b+3)
        S+=cnt*v; first.append(v); near+=cnt*v if D<10 else 0; D=b
        if D>Dend and v<1e-20: break
    tot=2*hi**2*S/4*(1+1e-12); t3=0.
    for n in (3,4,5):                              # sites by D(start); min D >= D(start)-n-1
        H=cls(lo,hi,n); D=0; S3_=sumN(0,n+1)*2.
        while True:
            b=D+1 if D<30 else int(D*1.05)+1; v=H(D); S3_+=sumN(D+n+1,b+n+1)*v; D=b
            if D>Dend and v<1e-20: break
        t3+=2*hi**n*3*2**n*S3_/4
    K=int(4*Dend); t3+=sum(6*(2*hi)**n/4*2*sumN(0,K+n) for n in range(6,80))       # n>=6: trivial bound 2 for D<=4 Dend; farther out Dhat<1e-20
    if verbose: print("   kappa=%.4g: Dhat(D),D=0..12:"%hi,["%.3f"%z for z in first[:13]],"; n=2 part %.6f (D<10: %.6f), n>=3 part %.2e, blocks %d"%(tot,2*hi**2*near/4,t3,len(first)))
    return tot+t3
def tiny(k):
    """per vortex, both patterns: det B on |w|<Omega and closed walks of the frequencies |w|>Omega; closed walks from a site at distance D around a vortex have >=2D+6 steps"""
    b=sum(6*(D//2+1)*sum(2*2**(m-1)*3*k**m/m for m in range(2*D+6,2*D+90)) for D in range(80)); a=math.log(1/(4*k)); N=6*math.exp(a)/(1-2*k*math.exp(a)); Om=2*N
    h=sum(6*(D//2+1)*2*math.exp(-a*(2*D+6)) for D in range(80))*sum((N/Om)**m*2*Om/(m*(m-1)) for m in range(2,300))/(4*math.pi); return (1+2/9.)*(2*Om*b/(4*math.pi)+h)
if __name__=="__main__":
    print("RESULT delta(0.001) <= %.6f  (ball arithmetic, one weight a per D)"%delta(1e-3,1e-3,cls=Dhat),flush=True)
    for k in (5e-4,1e-3,1.1e-3,1.2e-3): print("RESULT delta(%.4g) <= %.6f (weight a depends on tau); frequency cut and det B: %.1e"%(k,delta(k,k,k==1e-3),tiny(k)),flush=True)
    hi=1e-3; worst=0; m=0
    while hi>1e-13:
        lo=hi/(2**(1/16) if hi>8e-4 else 2**(1/4) if hi>1e-4 else 4); d=delta(lo,hi)+tiny(hi); worst=max(worst,d); m+=1
        if m<=3 or hi<4e-13: print("   [%.4g,%.4g] delta <= %.4g"%(lo,hi,d),flush=True)
        hi=lo
    print("RESULT sup over kappa in [%.1e,1e-3] (%d intervals): delta <= %.6f"%(hi,m,worst))

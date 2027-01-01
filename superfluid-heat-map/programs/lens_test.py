# Independent test of the lens theorem. x by direct integration over the frequency o (root finding at every o, no substitution).
import numpy as np, mpmath as mp, resource
rng=np.random.default_rng(20270101)
N=720; th=(np.arange(N)+.5)*2*np.pi/N
def line(k):                                   # random Fermi line: weight n(th)>0, velocity square, d-wave gap with random harmonics (fourfold)
    if k==0: return np.ones(N)/N,np.ones(N),np.cos(2*th)
    a=rng.uniform(-.7,.7); b=rng.uniform(-.25,.25); n=np.exp(1.5*a*np.cos(4*th)+b*np.cos(8*th)); v=np.exp(-1.5*rng.uniform(0,1)*a*np.cos(4*th)+rng.uniform(-.3,.3)*np.cos(8*th)); n/=n.sum()
    return n,v*v/(n@(v*v)),np.cos(2*th)*(1+rng.uniform(-.4,.4)*np.cos(4*th))
def g(L,w): return (L[0]*(w[:,None]/np.sqrt(w[:,None]**2+L[2]**2))).sum(1)
def F(L,w): return (L[0]*L[1]*L[2]**2/(w[:,None]**2+L[2]**2)**1.5).sum(1)
def S(G,c2,y): return ((G*(1+c2))[:,None]*y/(c2[:,None]+y*y)).sum(0)   # c2 = cot^2
t,wq=np.polynomial.legendre.leggauss(64); t=(t+1)/2; wq=wq/2
def solve(L,G,c2,o):                           # bisection in log w: o-w+S(g(w)) has one sign change
    lo=np.full(len(o),1e-9); hi=o+G.sum()*(1+1e3)+1
    for _ in range(70):
        m=np.sqrt(lo*hi); s=m-S(G,c2,g(L,m))-o; lo=np.where(s<0,m,lo); hi=np.where(s<0,hi,m)
    return np.sqrt(lo*hi)
def xy(L,G,c2):
    sc=1.+G.sum(); o=sc*t**2/(1-t); do=sc*wq*(2*t-t*t)/(1-t)**2; w=solve(L,G,c2,np.r_[1e-14,o]); return float(do@F(L,w[1:])),float(g(L,w[:1])[0])
def edges(L,y):
    lo,hi=1e-9,1e3
    for _ in range(80):
        m=np.sqrt(lo*hi)
        if g(L,np.array([m]))[0]<y: lo=m
        else: hi=m
    return xy(L,np.array([m/y]),np.array([1e16])),xy(L,np.array([m*y]),np.array([0.]))
if __name__=='__main__':
    worst=9; best=[]; W=[]
    for k in range(12):
        L=line(k); ends=(L[0]@(L[1]*L[2]**2))/(L[0]@L[2]**2)
        for j in range(25):
            q=rng.integers(1,5); G=rng.dirichlet(np.ones(q))*np.exp(rng.uniform(np.log(.1),np.log(1.5))); c2=np.exp(rng.uniform(-9,9,q)); x,y=xy(L,G,c2)
            if y<.05: continue                       # the grid of 720 angles does not resolve smaller values
            (xb,yb),(xu,yu)=edges(L,y)
            worst=min(worst,x-xb,xu-x); W.append(xu-xb); assert abs(yb-y)+abs(yu-y)<1e-8
    print('%d random mixtures, 12 lines:'%len(W),'smallest distance to an edge %.2e (negative = outside), largest width of the lens %.3f'%(worst,max(W)))
    r=0.; seen=[]; bad=0.                                    # lever rule: x is the mean of the pure values, weights = shares of the rate at zero energy
    for k in range(40):
        L=line(k%5); q=3; G=rng.dirichlet(np.ones(q))*rng.uniform(.3,1.2); c2=np.exp(rng.uniform(-5,5,q)); x,y=xy(L,G,c2); h=G*(1+c2)*y/(c2+y*y); w0=h.sum()
        if y<.05: continue
        pure=[xy(L,np.array([w0*(b+y*y)/(y*(1+b))]),np.array([b]))[0] for b in c2]; seen.append(max(pure)-min(pure)); r=max(r,abs(x-h@pure/w0)); bad=max(bad,abs(x-G@pure/G.sum()))
    print('lever rule: %d mixtures, pure values differ by up to %.3f, largest deviation %.1e; control with normal-state rates as weights: %.1e (must be large)'%(len(seen),max(seen),r,bad))
    # must fail: energy-dependent deviation (rate that is no mixture: S = G g^3, steeper than weak) must leave the lens
    L=line(0); y0=.4; (xb,_),(xu,_)=edges(L,y0); pass
    lo,hi=1e-9,1e3
    for _ in range(80):
        m=np.sqrt(lo*hi); lo,hi=(m,hi) if g(L,np.array([m]))[0]<y0 else (lo,m)
    u=np.geomspace(m,1e4,200001); S3=m*(g(L,u[::200])/y0)**3; S3=np.interp(np.log(u),np.log(u[::200]),S3); Fu=np.interp(np.log(u),np.log(u[::200]),F(L,u[::200])); o=u-S3; x3=float((.5*(Fu[1:]+Fu[:-1])*np.diff(o)).sum())
    print('control S ~ g^3 at y=.4: x=%.4f, lens [%.4f, %.4f], outside: %s'%(x3,xb,xu,not xb<=x3<=xu))
    # 30 digits, three points, two lines
    mp.mp.dps=34; pass
    for name,a in (('circle',mp.mpf(0)),('line',mp.mpf('.5'))):
        T=[(i+mp.mpf(1)/2)*mp.pi/(2*240) for i in range(240)]; n=[mp.exp(a*mp.cos(4*s)) for s in T]; v2=[mp.exp(-a*mp.cos(4*s)) for s in T]; Z=mp.fsum(n); n=[z/Z for z in n]; z=mp.fsum(p*q for p,q in zip(n,v2)); nv=[p*q/z for p,q in zip(n,v2)]; D2=[mp.cos(2*s)**2 for s in T]
        gm=lambda w:w*mp.fsum(p/mp.sqrt(w*w+d) for p,d in zip(n,D2)); gp=lambda w:mp.fsum(p*d/(w*w+d)**mp.mpf(1.5) for p,d in zip(n,D2)); Fm=lambda w:mp.fsum(p*d/(w*w+d)**mp.mpf(1.5) for p,d in zip(nv,D2))
        def run(mix,o):
            Sm=lambda y:mp.fsum(G*y/(c+s*y*y) for G,s,c in mix); dS=lambda y:mp.fsum(G*(c-s*y*y)/(c+s*y*y)**2 for G,s,c in mix)   # s=sin^2, c=cos^2 of the phase shift
            w=o+mp.fsum(G for G,_,_ in mix)*3+1
            for _ in range(80):
                h=w-Sm(gm(w))-o; d=h/(1-dS(gm(w))*gp(w)); w2=w-d; w=w2 if w2>0 else w/2
                if abs(d)<mp.mpf(10)**-33*w: break
            return w
        def xm(mix):                            # exp-sinh rule in o
            r=[]
            for h in (mp.mpf(1)/16,mp.mpf(1)/24):
                s=mp.mpf(0)
                for k in range(-int(5/h),int(4.6/h)+1):
                    q=k*h; o=mp.exp(mp.pi/2*mp.sinh(q)) if abs(q)<4.2 else None
                    if o is None or o<mp.mpf(10)**-34 or o>mp.mpf(10)**18: continue
                    s+=h*o*mp.pi/2*mp.cosh(q)*Fm(run(mix,o))
                r.append(s)
            return r
        mix=[(mp.mpf('.15'),mp.mpf('.3'),mp.mpf('.7')),(mp.mpf('.1'),mp.mpf('.9'),mp.mpf('.1'))]; w0=run(mix,mp.mpf(0)); y=gm(w0); X=xm(mix); B=xm([(w0/y,mp.mpf(0),mp.mpf(1))]); U=xm([(w0*y,mp.mpf(1),mp.mpf(0))])
        print(name,'y',mp.nstr(y,30)); print('  weak ',mp.nstr(B[1],30),'| mix',mp.nstr(X[1],30),'| unitary',mp.nstr(U[1],30),'| step change',mp.nstr(max(abs(p[0]-p[1]) for p in (X,B,U)),2),'| inside',B[1]<X[1]<U[1],flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

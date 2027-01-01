# functions, table, random tests, dirt, spread of T_c. numpy only. k_B = 1
import numpy as np, resource, sys
rng=np.random.default_rng(7)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
# Y by direct quadrature in E (not in u): E = x + v^2 removes the root singularity
V=np.linspace(0,7.5,1501); W=np.full(V.size,V[1]); W[0]=W[-1]=V[1]/2
def Yn(x):
    x=np.maximum(np.atleast_1d(np.asarray(x,float)),1e-12)[...,None]; E=x+V**2
    w=2*E/np.sqrt(V**2+2*x)                       # dE E/sqrt(E^2-x^2), dE = 2 v dv
    h=2*np.exp(-E)/(1+np.exp(-E))**2
    Y=(w*h*W).sum(-1); n=(w*h*(E*np.tanh(E/2))*W).sum(-1)/Y-1   # T-derivative at fixed gap
    return Y,n
def inv(f,t,a=1e-6,b=60.):
    for _ in range(80):
        m=(a+b)/2
        if f(m)<t: a=m
        else: b=m
    return (a+b)/2
n=lambda x: Yn(x)[1][0]
zt=lambda x: x*np.tanh(x/2)-1
if __name__=='__main__':
    print('exponent -> largest gap/T: sheets X(n), any positive energy weight Z(n)')
    print('  '.join('%.2g: %.3f %.3f'%(k,inv(n,k),inv(zt,k)) for k in (.5,1,1.5,2,2.5,3,3.5,4,5,6)))
    print('two readings at T and 2T, ratio 2^n: gap/T',' '.join('%.3g: %.3f'%(k,2*inv(lambda x:Yn(x)[0][0]/Yn(2*x)[0][0],2.**k,1e-3,40)) for k in (1,1.5,2,2.5,3,4,6)))
    xs=np.linspace(.02,30,3000); d=xs-np.array([n(x) for x in xs]); i=d.argmax()
    print('max of x-n(x) = %.4f at x = %.2f, n = %.2f; x-n<1/2 from x = %.2f (n = %.2f) on; n increasing: %s'%(d[i],xs[i],xs[i]-d[i],xs[np.where(d>.5)[0].max()],(xs-d)[np.where(d>.5)[0].max()],np.all(np.diff(xs-d)>0)))
    dz=xs-np.array([zt(x) for x in xs]); print('max of x-Zexp(x) = %.4f'%dz.max())
    # random bands + Landau matrices; gaps falling with T; the measured quantity is lambda(T)-lambda(T0)
    def s_of(T,D,p,v,F):
        y=Yn(D/T)[0]; X=np.diag(1/(p*y)); J=(np.eye(len(D))+F@np.diag(p))@v
        D0=J@np.linalg.solve(np.diag(1/p)+F,J); return J@np.linalg.solve(X+F,J)/D0, y
    bad=np.zeros(5,int); N=4000; tight=9.
    for it in range(N):
        K=rng.integers(1,6); p=rng.dirichlet(np.ones(K)); v=rng.normal(size=K); D=10**rng.uniform(-1,.5,K)
        A=rng.normal(size=(K,K)); F=A+A.T; q=np.sqrt(p); M=q[:,None]*F*q; e=np.linalg.eigvalsh(M)
        F=F*rng.uniform(0,1)*(.95/max(1e-9,-e[0]) if rng.random()<.7 and e[0]<0 else 10/abs(e).max())
        M=q[:,None]*F*q; e=np.linalg.eigvalsh(M)
        if e[0]<=-.97: F=F*.9/-e[0]; e=e*.9/-e[0]
        if it%3==0: F=0*F; e=0*e
        f=max(0,e[-1]); T1=10**rng.uniform(-1.3,-.2); T2=T1*rng.uniform(1.02,3); T0=T1*rng.uniform(0,.95); a=rng.uniform(0,.5,K)
        gap=lambda T: D*np.sqrt(1-a*(T/T2)**2)
        s0,_=s_of(max(T0,1e-2),gap(T0),p,v,F); s1,y1=s_of(T1,gap(T1),p,v,F); s2,y2=s_of(T2,gap(T2),p,v,F)
        m=gap(T2).min(); Ya,na=Yn(m/T2); Yb,_=Yn(m/T1); Y1,Y2=Yb[0],Ya[0]
        lam=lambda s:(1-s)**-.5
        if s1<1e-11 or 1-s2<1e-9: continue
        R=s2/s1; Rl=(lam(s2)-lam(s0))/(lam(s1)-lam(s0)) if s1>s0*1.0001 else np.inf
        r=Y1/Y2; B=(1+r*f*Y2)/(r*(1+f*Y2))
        bad[0]+=R<B*(1-1e-9); bad[1]+=Rl<B*(1-1e-7); bad[2]+=(f>0)&(R<(1/r)*(1-1e-9)); tight=min(tight,R/B)
        h=1e-4; sa,_=s_of(T2*(1-h),gap(T2*(1-h)),p,v,F); loc=np.log(s2/sa)/-np.log1p(-h)
        bad[3]+=loc<na[0]/(1+f*Y2)*(1-1e-3)
        g2=lambda T: D*(1+1.5*(T/T2)**2); sb,_=s_of(T1,g2(T1),p,v,F); sc,_=s_of(T2,g2(T2),p,v,F); m2=g2(T2).min()
        bad[4]+=(sc/sb)<(Yn(m2/T2)[0][0]/Yn(m2/T1)[0][0])*(1-1e-9)
    print('random sets',N,': violations two-temperature',bad[0],' measured lambda(T)-lambda(T0)',bad[1],' local exponent',bad[3],' smallest ratio %.6f'%tight)
    print('controls (must fail): Landau factor left out',bad[2],' gaps that rise with T',bad[4])
    # dirt: isotropic scatterers, Q on the Matsubara axis and L(E) on the real axis
    def selfe(w,Dl,wt,kind,G,c,cpl=False):
        W0=w[None,:]; wt_=w[None,:]+G+0j if cpl else w[None,:]+G*np.ones((len(Dl),1)); De=Dl[:,None]*np.ones_like(wt_)
        W1=wt_*np.ones_like(De); p=wt[:,None]
        for k in range(6000):
            R=np.sqrt(W1**2+De**2)
            if cpl: R=np.where(R.real<0,-R,R)
            g=(p*W1/R).sum(0); f=(p*De/R).sum(0)
            if kind=='pot': t=G/(c*c+g*g+f*f)*(1+c*c); a,b=t*g,t*f
            elif kind=='mag': J=c; den=((1-J*J)**2+4*J*J*g*g); a=G*(1+J*J)*g/den; b=-G*(1-J*J)*f/den
            nW=W0+a; nD=Dl[:,None]+b; er=max(abs(nW-W1).max(),abs(nD-De).max()); W1=.6*nW+.4*W1; De=.6*nD+.4*De
            if er<1e-13*(1 if not cpl else 1e3): break
        R=np.sqrt(W1**2+De**2)
        if cpl: R=np.where(R.real<0,-R,R)
        return (p*De**2/R**3).sum(0),(p*W1/R).sum(0)
    one=np.ones(1)
    cases=[('s, Born, G=.3',one,one,'pot',.3,30.),('s, Born, G=5',one,one,'pot',5.,30.),('s, unitary, G=5',one,one,'pot',5.,.01),
      ('magnetic Born G=.1',one,one,'mag',.1,.02),('magnetic Born G=.5',one,one,'mag',.5,.02),('magnetic J=.5 G=.05',one,one,'mag',.05,.5),('magnetic J=.8 G=.02',one,one,'mag',.02,.8),
      ('s+- Born G=.3',np.array([1,-.6]),np.array([.55,.45]),'pot',.3,30.),('s+- c=.5 G=.05',np.array([1,-.6]),np.array([.55,.45]),'pot',.05,.5),('s++ 1/.3 Born G=.5',np.array([1,.3]),np.array([.5,.5]),'pot',.5,30.),
      ('s+- c=1 G=.02',np.array([1,-1.]),np.array([.6,.4]),'pot',.02,1.)]
    print('case | edge | min of L/rho0 above edge | lowest n(T)-n_sheet(edge/T), lowest n(T)-n_any(edge/T) over T=.07..%s edge' % '.5')
    for nm,Dl,wt,kd,G,c in cases:
        eta=2e-4; E=np.linspace(0,3,3001); P,g=selfe(eta-1j*E,Dl,wt,kd,G,c,True)
        N=g.real; ed=E[np.where(N>.02)[0][0]] if (N>.02).any() else 9
        # L(E) = Im int_0^{E+i eta} P dz ; P dz with z = i w
        Lr=(np.cumsum((P[1:]+P[:-1])/2)*(E[1]-E[0])).imag
        rho0=None; TT=np.array([.07,.1,.14,.2,.3,.4,.5])*max(ed,.05); o=[]
        for T in TT:
            ss=[]
            for tt in (T*(1-.01),T*(1+.01)):
                M=int(150/(2*np.pi*tt)); w=(np.arange(M)+.5)*2*np.pi*tt; Qa,_=selfe(w,Dl,wt,kd,G,c)
                m9=M*9; w9=(np.arange(m9)+.5)*2*np.pi*tt/9; Qb,_=selfe(w9,Dl,wt,kd,G,c); I=Qb.sum()*2*np.pi*tt/9; ss.append(1-Qa.sum()*2*np.pi*tt/I); rho0=I
            if ss[0]>3e-8: o.append((np.log(ss[1]/ss[0])/np.log(1.01/.99),ed/T))
        if ed<.01: print('%-22s gapless, smallest weight %.3f'%(nm,(Lr[1:]/rho0).min())); continue
        lo=min(a-n(b) for a,b in o); lz=min(a-zt(b) for a,b in o); k=np.where(E[1:]>ed+.004)[0]
        print('%-22s %.3f  %.3f  %+.3f  %+.3f'%(nm,ed,(Lr[k]/rho0).min(),lo,lz))
    # films: relative spread sig of T_c (gap 1.76 or .5 times the local T_c), share p of weakly superconducting regions
    t=np.array([.05,.1,.15,.2]); x,wg=np.polynomial.hermite_e.hermegauss(60); wg=wg/wg.sum()
    for g0 in (.5,1.76):
        for sg in (0,.1,.2,.3):
            q=np.clip(1+sg*x,.02,None); e=[]
            for T in t:
                f=lambda T:(wg*q*Yn(g0*q/T)[0]).sum(); e.append(np.log(f(T*1.01)/f(T/1.01))/(2*np.log(1.01)))
            print('uniform gap %.2f Tc, spread %.1f: exponent at .05 .1 .15 .2 Tc:'%(g0,sg),' '.join('%.2f'%a for a in e),' ceiling/Tc from it:',' '.join('%.2f'%(inv(n,a)*T) for a,T in zip(e,t)))
    print('peak MB %.0f'%peak())

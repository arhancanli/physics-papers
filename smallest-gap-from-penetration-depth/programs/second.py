# second program, written from the statements only: random crystals, quasiclassical equations solved directly, falling gaps with dirt,
# second reading of two UTe2 curves, design, spread of Tc, warm sample. argv: folder of the points
import numpy as np, sys, resource
from scipy.optimize import brentq, nnls
S=sys.argv[1]; rng=np.random.default_rng(77); gl,gw=np.polynomial.legendre.leggauss(160)
def YN(x):
    x=np.atleast_1d(np.asarray(x,float)); U=np.sqrt(1600.+80*x); v=(gl+1)/2; u=U[...,None]*v**2; ww=U[...,None]*v*gw
    e=np.sqrt(u*u+x[...,None]**2); h=.5/np.cosh(np.minimum(e,700)/2)**2
    Y=(h*ww).sum(-1); return Y,(h*np.tanh(e/2)*(x[...,None]**2)/e*ww).sum(-1)/Y
Y=lambda x:YN(x)[0]; nu=lambda x:YN(x)[1]
gx=np.linspace(0,80,16001); ly=np.concatenate([np.log(Y(c)) for c in np.array_split(gx,40)]); gn=np.concatenate([nu(c) for c in np.array_split(gx,40)])
Yt=lambda x:np.exp(np.interp(x,gx,ly)-np.maximum(np.asarray(x)-80,0)); X=lambda n:np.interp(n,gn,gx)
def D2(R,T1,T2): return brentq(lambda D:np.interp(D/T2,gx,ly)-np.interp(D/T1,gx,ly)-np.log(R),1e-9,80*T1)
viol=[0]*6; gapm=9; tight=0
for c in range(2000):
    K=rng.integers(1,9); g0=10**rng.uniform(-1,1,K); p=rng.dirichlet(np.ones(K)*.5); a=rng.uniform(0,.6,K); q=rng.uniform(.3,4,K); Tm=g0.max()
    T=10**rng.uniform(-2,0)*Tm; T=max(T,g0.min()/25); T0=T*rng.uniform(0,.9); T2=T*rng.uniform(1.05,3)
    gap=lambda t:g0*(1-a*np.minimum(t/(3.2*Tm),1)**q); up=lambda t:g0*(1+3*a*(t/T)**q)
    J=rng.normal(size=K)*np.sqrt(p); A=rng.normal(size=(K,K)); F=(A+A.T)*rng.uniform(0,2); ev=np.linalg.eigvalsh(F); F=F*(1 if ev[0]>-.9 else .9/-ev[0]); f=max(0,np.linalg.eigvalsh(F)[-1]); K0=J@np.linalg.solve(np.eye(K)+F,J)
    s=lambda t,G=gap:float(p@Yt(G(t)/t)) if t>0 else 0.
    def sF(t):
        y=np.maximum(Yt(gap(t)/t),1e-300); r=np.sqrt(y); return float((J*r)@np.linalg.solve(np.eye(K)+r[:,None]*F*r,J*r)/K0) if t>0 else 0.
    lam=lambda s:np.expm1(-.5*np.log1p(-s)); L=lambda t,s:lam(s(t))-lam(s(T0))
    e=2e-4
    def ex(s): return np.log(L(T*(1+e),s)/L(T*(1-e),s))/np.log((1+e)/(1-e))
    if s(T)<1e-11 or s(T2)>.999: continue
    n=ex(s); m=gap(T).min(); tol=2e-3
    viol[0]+=1; viol[1]+=m>X(n)*T*(1+tol); gapm=min(gapm,X(n)*T/m)
    d=D2(L(T2,s)/L(T,s),T,T2); viol[2]+=gap(T2).min()>d*(1+tol)
    if 1e-11<sF(T)<.99:
        nF=ex(sF); b=nu(m/T)[0]; viol[3]+=nF<b/(1+f*Yt(m/T))*(1-tol)-1e-3; viol[4]+=nF<b*(1-tol)-1e-3
    su=lambda t:s(t,up); viol[5]+=up(T).min()>X(ex(su))*T*(1+tol) if su(T)<.99 and su(T)>1e-11 else 0
print('cases %d; violations: exponent %d, two readings %d, Landau form %d; controls: Landau without factor %d, gaps that rise %d; smallest X(n)T/m %.4f'%(*viol,gapm))
# Eilenberger, uniform gap, direct solution at finite flow q (not linearised)
def solve(w,q,v,wt,W,cs2=None,Gu=0):
    n=len(v); g=np.ones(n)*w/np.hypot(w,1)+0j; h=np.ones(n)/np.hypot(w,1)+0j
    for _ in range(4000):
        if cs2 is None: a=w+1j*q*v+W@g; b=1+W@h
        else:
            G,H=wt@g,wt@h; d=cs2+(1-cs2)*(G*G+H*H); a=w+1j*q*v+Gu*G/d; b=1+Gu*H/d
        r=np.sqrt(a*a+b*b); g2,h2=a/r,b/r
        if abs(g2-g).max()+abs(h2-h).max()<1e-15: break
        g,h=g2,h2
    return (wt*v)@g2.imag/q
Q=lambda w,G:1/((w*w+1)*(np.sqrt(w*w+1)+G)); bad=0
v,wt=np.polynomial.legendre.leggauss(24); wt=wt/2
for w in (.2,1.,3.):
    for cs2 in (1.,.5,.02): bad=max(bad,abs(solve(w,1e-4,v,wt,None,cs2,1.3)/((wt@v**2)*Q(w,1.3))-1))
print('isotropic scatterers, Born to strong (cos^2 delta 1, .5, .02): largest relative difference to formula %.1e'%bad); bad=0; lo=9
for _ in range(6):
    n=7; wt=np.ones(n)/n; v=rng.normal(size=n); v-=v.mean(); A=rng.uniform(0,1,(n,n))**3*3; W=(A+A.T)/2; l,U=np.linalg.eigh(np.diag(W.sum(1))-W); c=(U.T@v)**2/n; lo=min(lo,l.min())
    bad=max(bad,abs(solve(.7,1e-4,v,wt,W)/(c@Q(.7,np.maximum(l,0)))-1))
print('scattering that depends on direction, random sheets: difference to the sum over eigenvalues %.1e, smallest eigenvalue %.1e'%(bad,lo))
# UTe2
def ceil(t,s,e,d=9):
    grid=lambda lo:np.geomspace(lo,8,90); M=lambda g:np.hstack([Yt(g[None]/t[:,None]),np.ones((len(t),1)),-np.ones((len(t),1))])/e[:,None]
    def chi(lo):
        A=M(grid(lo)); z=np.sqrt((A*A).sum(0))+1e-200; return nnls(A/z,s/e,maxiter=9000)[1]**2
    b=chi(2e-3); return brentq(lambda m:min(chi(m),1e6)-b-d,2e-3,4,xtol=1e-3),b
for T0 in (.04,.02,.01):
    t=np.linspace(T0,.28,30); print('design T0 %.2f'%T0,' '.join('%.4f: %.3f'%(q,ceil(t,5*t*t,np.full(30,q))[0]) for q in (2e-3,5e-4,2e-4)))
for n in 'ac':
    d=np.loadtxt(S+'/second_reading_A1_%s.txt'%n); t,y=d[:,0],d[:,1]; s=1-(1+y)**-2; r=s-np.polyval(np.polyfit(t,s,5),t); sg=max(np.sqrt(r@r/(len(t)-6)),3e-4); q=.001 if n=='a' else .002
    print('UTe2 #A1 %s, second reading, %d points from %.3f, scatter %.4f: ceiling A %.3f, B %.3f'%(n,len(t),t[0],sg,ceil(t,s,np.full(len(t),sg))[0],ceil(t,s,np.full(len(t),max(sg,q)))[0]))
# spread of Tc and warm sample, uniform gap 1.76
z=np.linspace(-5,5,2001); wz=np.exp(-z*z/2); wz/=wz.sum()
def nn(F,T,T0=0): e=1e-3; lam=lambda s:np.expm1(-.5*np.log1p(-s)); L=lambda t:lam(F(t))-(lam(F(T0)) if T0 else 0); return np.log(L(T*(1+e))/L(T*(1-e)))/np.log((1+e)/(1-e))
for sd in (.05,.1,.2):
    g=1.764*np.maximum(1+sd*z,1e-6); print('spread %.2f:'%sd,' '.join('%.2f: %.0f%%'%(T,100*X(nn(lambda t:float(wz@Yt(g/t)),T))*T/1.764) for T in (.1,.05)),end='; ')
print()
for h in (.5,1.,1.5): 
    F=lambda t,h=h:float(Yt(1.764/(t**4+(h*.08)**4)**.25)); print('sample at (T^4+T*^4)^(1/4), T=.08, T*=%.1f T: ceiling %.0f%% of gap'%(h,100*X(nn(F,.08,.2*.08))*.08/1.764),end='; ')

print()
# uniform gap with dirt: constant gap, weak-coupling gap, gap falling like a power of T (the last one leaves the hypotheses)
tq=np.arange(-170,171)*.02; dew=np.exp(np.pi/2*np.sinh(tq)); dww=.02*np.pi/2*np.cosh(tq)*dew; hl=(gl+1)/2
QD=lambda w,D,G:D*D/((w*w+D*D)*(np.sqrt(w*w+D*D)+G)); F0=lambda D,G:(QD(dew*D,D,G)*dww*D).sum()
def sd(T,D,G,D0=1.,M=3000):
    w=(2*np.arange(M)+1)*np.pi*T; W=2*M*np.pi*T; tail=(QD(W/hl,D,G)*W/hl**2*gw/2).sum(); return 1-(2*np.pi*T*QD(w,D,G).sum()+tail)/F0(D0,G)
def loc(f,T,e=1e-3): return np.log(f(T*(1+e))/f(T*(1-e)))/np.log((1+e)/(1-e))
w1=min(loc(lambda t:sd(t,1.,G),T)-nu(1/T)[0] for G,T in zip(10**rng.uniform(-2,2.5,300),rng.uniform(.07,.6,300)))
def Gq(x): u=np.sqrt(1600.+80*x)*hl**2; E=np.sqrt(u*u+x*x); return (2/(np.exp(E)+1)/E*np.sqrt(1600.+80*x)*hl*gw).sum()
Tc=np.exp(np.euler_gamma)/np.pi; gap=lambda T:brentq(lambda d:np.log(d)+Gq(d/T),1e-4,1.)
w2=min((loc(lambda t:sd(t,gap(t),G),x*Tc)-nu(gap(x*Tc)/x/Tc)[0],G,x) for G in (.1,1,10,100) for x in np.linspace(.14,.97,30))
print('dirt, 300 random rates, constant gap: lowest n-nu(gap/T) %.1e; weak-coupling gap: %.3f (rate %g, T/Tc %.2f); gap(.28 Tc)/gap(0) = %.4f'%(w1,*w2,gap(.28*Tc)))
for G in (0,10):
    D=lambda T:1-.5*T*T; n=loc(lambda t:sd(t,D(t),G),.08); print('control, gap 1-T^2/2, rate %g, T=.08: n %.2f, X(n)T = %.3f, true gap %.3f'%(G,n,X(n)*.08,D(.08)))
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

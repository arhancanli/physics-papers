# Second set of programs, written separately from the a_ programs (no common code). Parts: const (interval arithmetic), lemma, slab, example (floating point).
# K0 is computed with a smooth cut-off in G, the same in the sum and in the self-field integral.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, mem
guard()
import numpy as np
part=sys.argv[1]; pi=np.pi
TH=(np.arange(64)+0.5)*pi/64                       # J3 by the midpoint rule, exact to 1e-13 for x<=60
def J3(x):
    x=np.atleast_1d(x); o=np.empty(x.shape); f=x.ravel(); r=np.empty(f.size)
    for i in range(0,f.size,8192): r[i:i+8192]=np.cos(3*TH[None,:]-f[i:i+8192,None]*np.sin(TH)[None,:]).mean(1)
    return r.reshape(x.shape)
def gh(x):
    x=np.maximum(np.atleast_1d(np.asarray(x,float)),1e-2); return np.where(x<0.05,1-x*x/16+x**4/640,48*J3(x)/x**3)
XM=60.
def chi(x):
    t=np.clip((x-XM/2)/(XM/2),1e-9,1-1e-9); a=np.exp(-1/t); b=np.exp(-1/(1-t)); return b/(a+b)
class Lat:
    def __init__(s,r0):
        s.r0=r0; n=int(XM/r0/(2*pi))+1; a=2*pi*np.arange(-n,n+1); X,Y=np.meshgrid(a,a); k=(np.hypot(X,Y)>0)&(np.hypot(X,Y)<XM/r0); s.X,s.Y=X[k],Y[k]
        x=(np.arange(60000)+0.5)*XM/60000; s.D=0.5*np.sum(x*x*gh(x)**2*chi(x))*XM/60000/r0**3
        s.q=None; c=(np.abs(s.X)<45)&(np.abs(s.Y)<45); s.nx,s.ny=s.X[c],s.Y[c]; s.setq(0.)
    def setq(s,q):
        if s.q==q: return
        P=np.hypot(s.X+q,s.Y); s.P2=P*P; s.g=gh(P*s.r0)**2*chi(P*s.r0); p=np.hypot(s.nx+q,s.ny); s.p2=p*p; s.gn=gh(p*s.r0)**2; s.q=q
    def K0(s,k,q=0.): s.setq(q); return s.D+2*pi*np.sum(s.g*(k*k-s.Y**2)/np.sqrt(s.P2-k*k))
    def v(s,k,q,d): s.setq(q); S=np.sqrt(s.p2-k*k); return 2*pi*np.sum(s.gn*(k*k-s.ny**2)/S*np.exp(-S*d))
def J(L,k,q,Q): return L.K0(k,q)+2*sum(L.v(k,q,d)*np.cos(Q*d) for d in range(1,7))
def solve(L,ainv,k,q,M):
    kap=np.sqrt(k*k-q*q); g=float(gh(q*L.r0)[0]); c0=2j*pi*k*k*g*g/kap; K0=L.K0(k,q); vs=[L.v(k,q,d) for d in range(1,7)]
    m=np.arange(M); D=np.abs(m[:,None]-m[None,:]); vt=np.zeros(max(M,8)); vt[1:7]=vs; A=-vt[D]-c0*np.exp(1j*kap*D)+(ainv-K0)*np.eye(M)
    z=m+.5; p=np.linalg.solve(A,g*np.exp(1j*kap*z)); T=1+c0/g*np.sum(p*np.exp(-1j*kap*z)); R=c0/g*np.sum(p*np.exp(1j*kap*z))
    return T,R,kap,K0,vs,g
def bloch(ainv,k,kap,K0,vs,g):
    f=lambda Q:(ainv-K0-2*sum(v*np.cos(Q*(d+1)) for d,v in enumerate(vs)))*2*np.sin((Q-kap)/2)*np.sin((Q+kap)/2)-2*pi*k*k*g*g*np.sin(kap)/kap
    lo,hi=kap,pi/2
    for _ in range(80):
        mid=(lo+hi)/2
        if f(mid)>0: hi=mid
        else: lo=mid
    return (lo+hi)/2
if part=='const':
    from mpmath import iv, mp, zeta, mpf; iv.dps=20; mp.dps=25
    P=2*iv.pi; k=iv.mpf('0.1'); V={d:iv.mpf(0) for d in range(1,9)}; W=iv.mpf(0)
    for a in range(0,9):
        for b in range(0,9):
            if a==b==0: continue
            mu=(1 if a==0 else 2)*(1 if b==0 else 2); G2=P*P*(a*a+b*b); s=iv.sqrt(G2-2*k*P*a-k*k); w=k*k if b==0 else P*P*b*b; G=iv.sqrt(G2)
            for d in V: V[d]+=mu*P*w/s*iv.exp(-s*d)
            W+=mu*P*P*b*b*G/(iv.exp(G)-1)
    tail=8*9*P*2*P*9*iv.exp(-P*9+k*2)*2; t2=8*9*(P*9)**3*iv.exp(-P*9)*4   # rings |n|_inf>=9, ratio of rings < 1/2
    up=lambda x: float(x.b)
    V={d:V[d]+iv.mpf([0,1])*tail for d in V}
    rest=V[8]*iv.exp(-6)*2
    print('interval upper ends: V1 %.7f V2 %.4e V3 %.4e'%(up(V[1]),up(V[2]),up(V[3])))
    for nm,f in (('V',lambda d:1),('V*',lambda d:2**d-1),('V**',lambda d:2**d+iv.mpf(2)**-d),('sum d^2V',lambda d:d*d)):
        print('  %s <= %.7f'%(nm,up(sum(f(d)*V[d] for d in V)+300*rest)))
    print('  (pi/2) sum Gx^2 G/(e^G-1) <= %.6f'%up(iv.pi/2*(W+t2)))
    beta=lambda s:(zeta(s,mpf(1)/4)-zeta(s,mpf(3)/4))/mpf(4)**s
    print("  sum' R^-3 /2 = %.6f ; sum' R^-5 = %.6f ; average factor at w=0.2: %.6f"%(2*zeta(mpf(3)/2)*beta(mpf(3)/2),4*zeta(mpf(5)/2)*beta(mpf(5)/2),(mp.hyp2f1(1.5,1.5,1,0.04)-1)/0.04))
if part=='lemma':
    for r0 in (0.1,0.05):
        L=Lat(r0); J0=J(L,0.,0.,0.); print('r0',r0,'K0(0) %.6f theta=(J0-4pi/3)/r0^2 = %.4f'%(L.K0(0.),(J0-4*pi/3)/r0**2))
        c=0;cd=0;rem=[]
        x=(np.arange(60000)+0.5)*XM/60000; s1=np.sum(gh(x)**2)*XM/60000/r0
        for k in (0.02,0.05,0.1):
            for q in (0.,0.5*k,0.99*k):
                for Q in (0.,k,3.6*k,1.):
                    v=J(L,k,q,Q)-J0; c=max(c,abs(v)*r0/(k*k+Q*Q))
                    if Q<=3.6*k: rem.append((v-0.75*s1*k*k)/(k*k))
                h=1e-3*k; cd=max(cd,abs(J(L,k+h,q,k)-J(L,k,q,k))/h*r0/k); 
                if q>0: cd=max(cd,abs(J(L,k,q,k)-J(L,k,q-h,k))/h*r0/k)
        print('   sup |J-J0| r0/(k^2+Q^2) = %.3f ; sup |dJ| r0/k = %.3f ; s1 r0 = %.4f ; remainder/k^2 in [%.2f,%.2f] ; mem %.0f'%(c,cd,s1*r0,min(rem),max(rem),mem()))
        for q in (0.,.05,.1): print('   static norm bound at fibre q=%.2f: %.4f'%(q,L.K0(0.,q)+2*sum(abs(L.v(0.,q,d)) for d in range(1,7))))
        del L
    # static interaction of the other (not excited) modes: dipole along x, lateral vector (0,pi), alternating layers
    L=Lat(0.1); n=int(XM/L.r0/(2*pi))+1; a=2*pi*np.arange(-n,n+1); X,Y=np.meshgrid(a,a+pi); P=np.hypot(X,Y); g=gh(P*L.r0)**2*chi(P*L.r0)
    print('static eigenvalue of the (0,pi,pi) mode, dipole along x: %.4f (r0=0.1)'%(L.D-2*pi*np.sum(g*X*X/P*np.sinh(np.minimum(P,300))/(np.cosh(np.minimum(P,300))+1))),'mem %.0f'%mem())
if part=='slab':
    rng=np.random.default_rng(77); Vs,Vss=.1661,.4143; wT=wR=0;vi=0;n=0;fl=0;ng=0;rows=[]
    for r0 in (0.1,0.06):
        L=Lat(r0)
        for i in range(90):
            k=10**rng.uniform(-2.5,-1); q=k*rng.choice([0.,rng.uniform(0,.95)]); n2=rng.uniform(1.01,12); M=int(rng.integers(1,160)); ainv=4*pi/(n2-1)+4*pi/3
            T,R,kap,K0,vs,g=solve(L,ainv,k,q,M); b=ainv-K0
            fl=max(fl,abs(abs(T)**2+abs(R)**2-1))
            if b<0.7: ng+=1; continue
            Q=bloch(ainv,k,kap,K0,vs,g); sm,sp=np.sin((Q-kap)/2),np.sin((Q+kap)/2); r=sm/sp; eta=Vs/(b-Vss-8*pi*k*k); den=1-r-4*sm*eta
            if den<=0: ng+=1; continue
            e=np.exp(1j*Q*M); T0=e*(1-r*r)/(1-r*r*e*e); R0=-r*(1-e*e)/(1-r*r*e*e)
            BT=4*sm*eta*(1+r)/den; BR=2*sm*eta*(3+r)/den; eT=abs(T*np.exp(1j*kap*M)-T0); eR=abs(R-R0); n+=1; vi+=(eT>BT)+(eR>BR); wT=max(wT,eT/BT); wR=max(wR,eR/BR)
    assert vi==0
    print('cases %d outside hypotheses %d violations %d ; max err/bound T %.3f R %.3f ; energy balance error %.1e ; mem %.0f'%(n,ng,vi,wT,wR,fl,mem()))
    # causality: imaginary frequencies w=i g
    L=Lat(0.1); b2=0.05; w0=1.0
    def Tim(ga,M,b2,w0):
        w=1j*ga; K=L.D+2*pi*np.sum(L.g*(w*w-L.Y**2)/np.sqrt(L.P2-w*w)); m=np.arange(M); D=np.abs(m[:,None]-m[None,:]); S=np.sqrt(L.p2-w*w)
        vt=[2*pi*np.sum(L.gn*(w*w-L.ny**2)/S*np.exp(-S*d)) if 0<d<7 else 0 for d in range(M)]; A=-np.array(vt)[D]-2j*pi*w*np.exp(1j*w*D)+((w0*w0-w*w)/b2-K)*np.eye(M)
        z=m+.5; p=np.linalg.solve(A,np.exp(1j*w*z)); return (1+2j*pi*w*np.sum(p*np.exp(-1j*w*z))).real, np.linalg.det(A).real
    L.setq(0.)
    for ga in (20.,60.,180.): print('  g(1-T(ig))/(2 pi M b^2), M=3, g=%g: %.5f'%(ga,ga*(1-Tim(ga,3,b2,w0)[0])/(2*pi*3*b2)))
    print('  sign of det on w=ig, M=3: alpha(0)=1/5:',[int(np.sign(Tim(x,3,.2,1.)[1])) for x in (.01,.1,.5,2,10)],' alpha(0)=1/4 (runaway):',[int(np.sign(Tim(x,3,.25,1.)[1])) for x in (.01,.1,.5,2,10)],'mem %.0f'%mem())
if part=='example':
    a=.3e-9; c=2.99792458e8; k0=2*pi*a/500e-9; wr=5*k0; M=round(1e-3/a)
    x=1.25/4.25; al=x/(4*pi/3); bet=al*(wr**2-k0**2); y=lambda k:4*pi/3*bet/(wr**2-k*k); nL=lambda k:np.sqrt((1+2*y(k))/(1-y(k)))
    for r0 in (0.1,0.05):
        L=Lat(r0); h=.02*k0; Qs=[]
        for k in (k0-h,k0,k0+h): ai=(wr**2-k*k)/bet; Qs.append(bloch(ai,k,k,L.K0(k),[L.v(k,0.,d) for d in range(1,7)],1.))
        ng=(Qs[2]-Qs[0])/2/h; nl=((k0+h)*nL(k0+h)-(k0-h)*nL(k0-h))/2/h
        print('r0',r0,'n_a %.6f n_LL %.6f n_g %.6f n_g(LL) %.6f delay %.4f ps, with LL index %.4f ps ; phase error (n_a-n_LL) k l = %.1f rad'%(Qs[1]/k0,nL(k0),ng,nl,(ng-1)*M*a/c*1e12,(nl-1)*M*a/c*1e12,(Qs[1]/k0-nL(k0))*k0*M),'mem %.0f'%mem())
print('RESULT ok (%s), mem %.0f MB'%(part,mem()))

# Numbers for the YbRh2Si2 device of arXiv 2206.00673v3 at 113 microampere. Inputs: zero-bias resistances printed in the caption of its Fig. 1;
# differential resistance, Fano factor and excess noise read from its Figs. 2A, 4, 3A by eye (+-0.5 ohm, +-0.003, +-0.05e-20 V^2/Hz).
import numpy as np, resource
kB=1.380649e-23; e=1.602176634e-19; L0=np.pi**2/3*(kB/e)**2
I=np.array([0,20,40,60,80,100,113])*1e-6
rd={3:[35.5,36.9,40,43.3,46,48.6,50.5],5:[42.2,42.9,44.5,46.5,48.8,51.1,52.6],7:[49.0,49.1,49.9,51,52.5,54.3,55.5],10:[57.8,57.8,57.9,58.3,59.2,60.3,61]}
Fm={3:.123,5:.078,7:.045,10:.026}; ex={3:1.28,5:1.00,7:.67,10:.44}
def M(T0,V,L):
    v=V/(2*T0*np.sqrt(L)); return T0/2*(1+(v+1/v)*np.arctan(v))
def bis(f,a,b):
    for _ in range(70):
        m=np.sqrt(a*b); a,b=(m,b) if f(m)>0 else (a,m)
    return m
def share(T0,V,L,P,N=800,scan=3,cut=False): # Theorem 3, smallest over the split of the heat between the ends; cut: L may depend on place, arcs end at their tops
    s=(np.arange(N)+.5)/N; best=9e9
    for t in np.linspace(0,1,scan):
        a=(1-P)*t; b=(1-P)*(1-t); x=2*a*s-s*s; y=2*b*(1-s)-(1-s)**2
        if cut: x=x*(s<=a); y=y*(1-s<=b)
        best=min(best,np.sqrt(T0**2+np.maximum(0,np.maximum(x,y))*V*V/L).mean())
    return best
def SV(x,i,V,r,t): return r*r*(2*x*e*i/np.tanh(e*V/2/kB/t)+(1-x)*4*kB*t/r)
def FF(S,i,V,r,t): return (S/r/r-4*kB*t/r)/(2*e*i/np.tanh(e*V/2/kB/t)-4*kB*t/r)
def inv(T0,x,kr=1.,kf=1.,kt=1.,raw=None):
    r=np.array(rd[T0])*kr; t=T0*kt; V=((r[1:]+r[:-1])/2*np.diff(I)).sum(); i=I[-1]; R=V/i
    S=SV(x*kf,i,V,r[-1],t) if raw is None else raw*1e-20+4*kB*t*r[0]
    Tb=S/4/kB/R; Tc=S/4/kB/r[-1]; g=lambda X:bis(lambda m:M(t,V,m*L0)-X,1e-2,1e5) if X>t else np.inf
    P=[1-bis(lambda q:Tb-share(t,V,k*L0,1-q),1e-3,1) if Tb>t and Tb<M(t,V,k*L0) else (1. if Tb<=t else 0.) for k in (1,1.5,2)]
    return R,V*1e3,Tb,M(t,V,L0),g(Tb),g(Tc),P
print('1. T0 | V/I ohm | V mV | T_noise K | floor K at L0 | smallest L/L0: Th.1b, Th.1c | least share lost sideways for L/L0 <= 1, 1.5, 2 || from the raw excess noise')
for T0 in rd:
    a=inv(T0,Fm[T0]); b=inv(T0,0,raw=ex[T0])
    print('   %2d | %.1f | %.2f | %.2f | %.2f | %.1f %.1f | %.2f %.2f %.2f || %.1f %.1f | %.2f'%((T0,)+a[:6]+tuple(a[6])+b[4:6]+(b[6][0],)))
print('2. 20 per cent errors: [L/L0 by Th.1b, share] for F+, F-, R+, R-, T+, T-; then the smallest of all 8 corners')
for T0 in rd:
    z=[inv(T0,Fm[T0],**d) for d in (dict(kf=1.2),dict(kf=.8),dict(kr=1.2),dict(kr=.8),dict(kt=1.2),dict(kt=.8))]; c=[inv(T0,Fm[T0],a,b,d) for a in (.8,1.2) for b in (.8,1.2) for d in (.8,1.2)]
    print('   %2d | '%T0+', '.join('%.1f %.2f'%(x[4],x[6][0]) for x in z)+' | %.1f %.2f'%(min(x[4] for x in c),min(x[6][0] for x in c)))
print('1b. least share lost for L/L0 <= 1 if L may also depend on the place, T0 = 3, 5, 7, 10 K: '+' '.join('%.2f'%(1-bis(lambda q:inv(T0,Fm[T0])[2]-share(T0,inv(T0,Fm[T0])[1]/1e3,L0,1-q,scan=21,cut=True),1e-3,1)) for T0 in rd))
# ---- resistance curve of the device at zero bias: caption and curve of Fig. 1C (0.49 and 0.605 of 164.7 ohm at 20 and 30 K), straight pieces
TR=np.array([0,3,5,7,10,20,30.]); RR=np.array([25.5,35.5,42.2,49.0,57.8,80.7,99.6])
def R0(T):
    k=np.clip(np.searchsorted(TR,np.real(T))-1,0,5); return RR[k]+(RR[k+1]-RR[k])/(TR[k+1]-TR[k])*(T-TR[k])
# ---- wire as a chain of n elements, SI units; no formula of the paper is used
def chain(l,A,rho,Lor,loss,T0,i,n=80):
    h=l/n; T=np.full(n+1,T0*1.)
    def res(T,i):
        te=(T[1:]+T[:-1])/2; R=rho(te)*h/A; q=Lor(te)*te/R*(T[:-1]-T[1:]); p=i*i*R; return q[:-1]-q[1:]+(p[:-1]+p[1:])/2-loss(T[1:-1],T0)*h*A
    def jac(T,i):
        J=np.zeros((n-1,n-1))
        for k in range(n-1):
            z=T.astype(complex); z[k+1]+=1e-20j; J[:,k]=res(z,i).imag/1e-20
        return J
    def sol(i,T):
        for s in ((.3,.7,1.) if T[1]==T0 else (1.,)):
            for it in range(60):
                d=np.linalg.solve(jac(T,i*s),-res(T,i*s)); a=1.
                while np.any(T[1:-1]+a*d<=0): a/=2
                T=T.copy(); T[1:-1]+=a*d
                if abs(d).max()<1e-11*T.max(): break
        return T
    T=sol(i,T); te=(T[1:]+T[:-1])/2; R=rho(te)*h/A; V=i*R.sum(); K=Lor(te)*te/R
    d=1e-4*i; vp=(i+d)*(rho((lambda u:(u[1:]+u[:-1])/2)(sol(i+d,T)))*h/A).sum(); vm=(i-d)*(rho((lambda u:(u[1:]+u[:-1])/2)(sol(i-d,T)))*h/A).sum(); r=(vp-vm)/2/d
    dR=rho(te+1e-20j).imag/1e-20*h/A; g=i*(dR[:-1]+dR[1:])/2; w=np.concatenate(([0],np.linalg.solve(-jac(T,i).T,g),[0]))
    S=(4*kB*te*R*(1+i*(w[1:]+w[:-1])/2)**2+4*kB*te**2*K*(w[1:]-w[:-1])**2).sum(); P=(loss(T[1:-1],T0)*h*A).sum()/(i*V)
    return V,V/i,r,S/4/kB/(V/i),FF(S,i,V,r,T0),T.max(),P
def atV(V,*a):
    l,A,rho,Lor,loss,T0=a; i=V/(rho(T0)*l/A)
    for _ in range(25):
        x=chain(*a,i)
        if abs(x[0]/V-1)<1e-5: break
        i*=V/x[0]
    return x,i
A=240e-9*60e-9; shape=lambda T:R0(T)/35.5
none=lambda T,T0:0*T
print('3. phonons as in crystals, kappa_ph = P T^2 (P = .022, .017 W/K^3 m, arXiv 1503.01991), carried ALONG the wire, nothing lost sideways, carriers at L0')
for name,r3 in (('all resistance in the wire',35.5*A/660e-9),('resistivity of the long wire',255*300e-9*60e-9/30e-6)):
    print('   %s: rho(3 K) = %.1f microohm cm; L/L0 at 3, 5, 7, 10 K for P = .022: '%(name,r3*1e8)+' '.join('%.1f'%(1+.022*T*r3*shape(T)/L0) for T in (3,5,7,10)))
r3=35.5*A/660e-9
for P in (.022,.017,.0022):
    for T0 in rd:
        x=chain(660e-9,A,lambda T:r3*shape(T),lambda T:L0+P*T*r3*shape(T),none,T0,113e-6); print('   P = %.4f, T0 = %2d: V/I %.1f, dV/dI %.1f ohm, T_noise %.2f K, F %.3f (measured %.3f), hottest %.1f K'%(P,T0,x[1],x[2],x[3],x[4],Fm[T0],x[5]))
print('4. test device, T0 = 3 K, resistivity of the long wire, loss 9.6e8 W/(K^4.7 m^3) (T^4.7 - T0^4.7) (arXiv 2402.09946), V = 1.5 mV; floor %.2f K'%M(3,1.5e-3,L0))
r3=255*300e-9*60e-9/30e-6
for l in (.66e-6,1e-6,3.3e-6):
    for kl,kr in ((1,1),(2,1),(.5,1),(1,1.2),(1,.8),(0,1)) if l<1.1e-6 else ((1,1),):
        x,i=atV(1.5e-3,l,A,lambda T:kr*r3*shape(T),lambda T:L0+0*T,lambda T,T0:kl*9.6e8*(T**4.7-T0**4.7),3.); print('   %.2f um, loss x %.1f, rho x %.1f: %.1f ohm, %.0f uA, share lost %.2f, T_noise %.2f K, F %.3f'%(l*1e6,kl,kr,x[1],i*1e6,x[6],x[3],x[4]))
# ---- Theorem 4: the resistance as a second thermometer, no noise measurement used
def Rfloor(T0,V,L,P=0.,N=1000):
    s=(np.arange(N)+.5)/N; o=9e9
    for t in (np.linspace(0,1,21) if P>0 else (.5,)):
        a=(1-P)*t; b=(1-P)*(1-t); u=np.maximum(0,np.maximum(2*a*s-s*s,2*b*(1-s)-(1-s)**2)) if P>0 else s*(1-s)
        o=min(o,1/np.mean(1/np.interp(np.sqrt(T0**2+u*V*V/L),TR,RR)))
    return o
print('5. T0 | V/I measured | floor at L0 | smallest L/L0 and least share lost from the resistance alone; the same with V/I +0.5 ohm | uniform temperature that gives this resistance, T_noise')
for T0 in rd:
    R,V,Tb=inv(T0,Fm[T0])[:3]; V=V/1e3; o=[]
    for dr in (0,.5): o+=[bis(lambda m:Rfloor(T0,V,m*L0)-R-dr,1e-1,1e4),1-bis(lambda q:R+dr-Rfloor(T0,V,L0,1-q),1e-3,.999999)]
    print('   %2d | %.1f | %.1f | %.1f %.2f ; %.1f %.2f | %.1f K, %.1f K'%((T0,R,Rfloor(T0,V,L0))+tuple(o)+(np.interp(R,RR,TR),Tb)))
print('5b. both thermometers together: one number of each model fitted to the measured V/I at 113 uA; then V/I, dV/dI ohm, T_noise K, F')
def fit(mod,target,a,b,T0):
    up=mod(b,T0,24)[0]>mod(a,T0,24)[0]; p=bis(lambda p:(target-mod(p,T0,24)[0])*(1 if up else -1),a,b); return p,mod(p,T0,60)
def one(f,Lor,loss,T0,n):               # f: share of the cold resistance that heats as a wire; the rest stays at T0
    x=chain(660e-9,A,lambda T:f*r5*shape(T),Lor,loss,T0,113e-6,n); c=(1-f)*R0(T0); R=x[1]+c; r=x[2]+c; Tn=(x[3]*x[1]+T0*c)/R; return R,r,Tn,FF(4*kB*Tn*R,113e-6,R*113e-6,r,T0)
r5=35.5*A/660e-9; WF=lambda T:L0+0*T
mods={'uniform, L = p L0, nothing lost':(lambda p,T0,n:one(1.,lambda T:p*L0+0*T,none,T0,n),1,200),'uniform, L0 + lattice, kappa_ph = p .022 T^2':(lambda p,T0,n:one(1.,lambda T:L0+p*.022*T*r5*shape(T),none,T0,n),.1,50),
      'uniform, L0, loss p (T^5 - T0^5)':(lambda p,T0,n:one(1.,WF,lambda T,T0:p*(T**5-T0**5),T0,n),1e8,1e13),'share p of the resistance heats with L0, nothing lost in it, the rest stays at T0':(lambda p,T0,n:one(p,WF,none,T0,n),.05,1)}
bis70=bis
def bis(f,a,b):
    for _ in range(26):
        m=np.sqrt(a*b); a,b=(m,b) if f(m)>0 else (a,m)
    return m
for T0 in rd:
    R,_,Tn=inv(T0,Fm[T0])[:3]; print('   T0 = %2d measured: %.1f %.1f %.1f %.3f'%(T0,R,rd[T0][-1],Tn,Fm[T0]))
    for nm,(mod,a,b) in mods.items(): p,x=fit(mod,R,a,b,T0); print('      %s: p = %.3g: %.1f %.1f %.1f %.3f'%((nm,p)+x))
bis=bis70
print('6. gold wire of the same paper, 0.67 um, 25.7 ohm, 226 uA, carriers at L0: floor (no loss), and with its coupling 5e9 /(K^3 m^2); measured .341 .33 .30 .307')
for G in (0,5e9):
    l=.67e-6; rg=25.7*1e-14/l; o=[chain(l,1e-14,lambda T:rg+0*T,lambda T:L0+0*T,lambda T,T0:G*(kB/e)**2/rg*(T**5-T0**5),t,226e-6)[4] for t in (3.,5.,7.,10.)]; print('   Gamma = %.0e: F = '%G+' '.join('%.3f'%x for x in o))
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

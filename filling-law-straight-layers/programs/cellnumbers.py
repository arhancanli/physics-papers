"""Battery and heat numbers, and one porous-electrode run with graded electronic conductivity. Sources of all inputs: see the paper."""
import numpy as np, math
from bound import C,Uh,general
F,R=96485.,8.314; mAh=3.6e4
def kL(c,T):   # Landesfeind and Gasteiger 2019, EC:EMC 3:7: conductivity S/m, D m2/s, thermodynamic factor, t+
    e=math.exp(1000/T); ka=.1*.521*(1+(T-228))*c*(1-1.06*math.sqrt(c)+.353*(1-3.59e-3*e)*c)/(1+c**4*1.48e-3*e)
    D=1e-10*1010*math.exp(1.01*c-1560/T-487*c/T)
    P=lambda p:p[0]+p[1]*c+p[2]*T+p[3]*c*c+p[4]*c*T+p[5]*T*T+p[6]*c**3+p[7]*c*c*T+p[8]*c*T*T
    return ka,D,P((25.7,-45.1,-.177,1.94,.295,3.08e-4,.259,-9.46e-3,-4.54e-4)),P((-12.8,-6.12,.0821,.904,.0318,-1.27e-4,.0175,-3.12e-3,-3.96e-5))
def kM(c,T):   # Lehnert et al. 2025, EC:EMC 3:7, simulation set; a = (1-t+)*TDF there is twice the usual product
    K=((-24.38,.1597,-2.067e-4),(8.677,-6.024e-2,7.73e-5),(-.538,3.093e-3,0)); ka=.1*c*sum(K[i][j]*c**i*T**j for i in range(3) for j in range(3))**2
    g=T-49.88-39.45*c; D=1e-4*10**(-3.047-619.1/g+c*(.5685+52.53/g)+c*c*(-.1962+20.50/g))
    a=1.085-.7761*math.sqrt(c)+2.365*(1-5.627e-3*(T-293.15))*c**1.5; return ka,D,a/2/(1-.373),.373
def kss(f,c,T):
    ka,D,th,tp=f(c,T); return ka/(1+2*ka*R*T*th*(1-tp)**2/(F*F*D*1000*c))
x0,x1=.0279,.9014
def U0(x): return .6379+.5416*np.exp(-305.5309*x)+.044*np.tanh(-(x-.1958)/.1088)-.1978*np.tanh((x-1.0571)/.0854)-.6875*np.tanh((x+.0117)/.0529)-.0175*np.tanh((x-.5692)/.0875)
U=lambda t:U0(x0+(x1-x0)*t)
def W(f,T,c0):   # steady state without anion flow: drop Phi(c) = int F D/((1-t+)k) dc from c to c0, and W = int_0^Phi k dPhi = int F D/(1-t+) dc
    c=np.linspace(c0,1e-3,4000); v=np.array([f(z,T) for z in c]); a=F*v[:,1]/(1-v[:,3])*1000; k=np.array([kss(f,z,T) for z in c]); d=c[0]-c[1]
    w=np.r_[0,np.cumsum(.5*(a[1:]+a[:-1]))*d]; ph=np.r_[0,np.cumsum(.5*(a[1:]/k[1:]+a[:-1]/k[:-1]))*d]; return lambda u:np.interp(u,ph,w),w[-1]
def P0(U,n=40000):   # uniform layer, k f = rho s = 1, front at zero: charge 2 P0 sqrt(T)
    th=1-np.arange(n+1)/n; v=U(th); dv=np.diff(v); lo,hi=0,10.
    for _ in range(50):
        p=.5*(lo+hi); q=p; xi=v[0]/p; ok=True
        for d in dv:
            q-=xi/2/n
            if q<=0: ok=False; break
            xi+=d/q
        lo,hi=(p,hi) if not ok else (lo,p)
    return p
if __name__=="__main__":
    c=C(U); pl=P0(U,4000); print("graphite U(0)=%.3f U(.5)=%.3f U(1)=%.3f V, U_h=%.4f, C=%.4f sqrt(V) (full everywhere %.4f), layers 1/2-1/2 %.4f; ratio any shape/layers in charge %.3f; control constant U: P0=%.4f (1/sqrt2)"%(U(0),U(.5),U(1),Uh(U),c,math.pi/4*math.sqrt(Uh(U)),pl,c/pl,P0(lambda t:1+0*t,4000)))
    for T in (298.15,318.15):
        for n,f in (("Landesfeind",kL),("Lehnert",kM)):
            cs=np.linspace(.3,2,171); k=[kss(f,z,T) for z in cs]; i=int(np.argmax(k)); print("T=%.0f K %s: 1 M: kappa %.3f D %.2e tdf %.2f t+ %.3f -> k %.3f; largest k %.3f at %.2f M"%(T,n,*f(1,T),kss(f,1,T),k[i],cs[i]))
            rho=F*33133*(x1-x0); V,wm=W(f,T,1.0); S=lambda th:V(U(th)); cs_,pl_=C(S,1500),P0(S,3000)
            print("   salt included, 1 M at the front: W(U_half)=%.4f, k U_half=%.4f, W when all salt is used %.4f A/m"%(S(np.array([.5]))[0],k[i]*U(.5),wm))
            for lab,val in (("any shape, salt ignored",c*math.sqrt(rho*k[i])),("any shape, salt included",cs_*math.sqrt(rho)),("straight half-half layers, salt",pl_*math.sqrt(rho)),("coating .35/5.5, salt",2*pl_*math.sqrt(rho*.65*.35/5.5))): print("   %-32s mAh/cm2 in 5,10,15 min:"%lab," ".join("%.2f"%(val*math.sqrt(60*m)/mAh) for m in (5,10,15)))
    dT=10.;t=60.;L=1.74e8;cm,cp=2700*900.,712*2200.; h=(np.arange(4000)+.5)/4000
    hp=L+cp*dT; Up=np.where(h*hp<L,dT,dT-(h*hp-L)/cp); s=math.sqrt(L*80*dT*t)
    print("heat AlSi12+octadecane 10 K 60 s: latent only any shape %.2f, layers %.2f MJ/m2; with sensible heat and wax conduction .36: %.2f"%(math.pi/4*s/1e6,s/math.sqrt(2)/1e6,general([(80*t,dT*(1-h),cm*dT),(.36*t,np.maximum(Up,1e-9),hp)],1500)/1e6),flush=True)
    # porous electrode, constant current, stop when electrode minus electrolyte potential (against lithium) reaches zero
    T=298.15; rho=F*33133*(x1-x0); f,tau,s=.35,5.5,.65; Q=3*mAh; L=Q/(rho*s); n=50; dx=L/n; xf=np.arange(1,n)*dx
    Usat=lambda y:np.where(y<1,U(np.clip(y,0,1)),U(1.)*(1-(y-1)/.01))
    def run(minutes,prof,i0fac):
        I=Q/(60*minutes); th=np.zeros(n)+1e-4; cc=np.ones(n); dt=60*minutes/400; j=np.full(n,I/L); tt=0
        k1=kss(kL,1,T)*f/tau
        while tt<60*minutes*.995:
            ka,D,td,tp=np.array([kL(max(z,.02),T) for z in cc]).T; td=np.clip(td,.5,8); tp=np.clip(tp,0,.5)
            kf=.5*(ka[1:]+ka[:-1])*f/tau; al=2*R*T/F*(td*(1-tp))
            sg={"metal":np.full(n-1,215.),"graded":k1*xf/(L-xf),"reversed":k1*(L-xf)/xf}[prof]
            K=1/(1/kf+1/sg); g=.5*(al[1:]+al[:-1])*np.diff(np.log(cc))/dx+I/sg
            ai0=3.84e5*6.48e-7*np.sqrt(1000*cc)*33133*np.sqrt(np.clip((x0+(x1-x0)*th)*(1-x0-(x1-x0)*th),.01,1))*i0fac
            E=lambda j:Usat(th+dt*j/(rho*s))-2*R*T/F*np.arcsinh(j/(2*ai0))
            for it in range(60):
                e=E(j); de=(E(j+1.)-e); fl=np.r_[I,K*(np.diff(e)/dx+g),0]; r=fl[:-1]-fl[1:]-dx*j
                J=np.zeros((n,n)); a=K/dx
                for q in range(n-1): J[q,q]+=a[q]*de[q]; J[q,q+1]-=a[q]*de[q+1]; J[q+1,q+1]+=a[q]*de[q+1]; J[q+1,q]-=a[q]*de[q]
                J-=dx*np.eye(n); d=np.linalg.solve(J,-r); m=np.abs(d).max(); j=j+d*min(1,.5*I/L/m if m>0 else 1)
                if m<1e-6*I/L: break
            e=E(j); front=e[0]-.5*dx*(I/(ka[0]*f/tau)-al[0]*(cc[0]-1)/(.5*dx)/1.0)
            if front<0 or cc.min()<.03: break
            th=th+dt*j/(rho*s); tt+=dt
            De=.5*(D[1:]+D[:-1])*f/tau; A=np.zeros((n,n)); w=De/dx**2*dt/f
            for q in range(n-1): A[q,q]+=w[q];A[q+1,q+1]+=w[q];A[q,q+1]-=w[q];A[q+1,q]-=w[q]
            w0=2*D[0]*f/tau/dx**2*dt/f; A[0,0]+=w0; b=cc-dt*(1-tp)*j/F/f/1000; b[0]+=w0; cc=np.maximum(np.linalg.solve(np.eye(n)+A,b),.01)
        fl=np.r_[I,K*(np.diff(e)/dx+g),0]; drop=(dx*(I-fl[1:-1])/sg).sum()
        return tt/(60*minutes)*3, cc.min(), drop, "front at zero" if front<0 else "salt gone" if cc.min()<.03 else "done"
    print("porous electrode, 3 mAh/cm2, thickness %.1f um, front held at 1 M; charge taken before the stop, smallest salt (M), electronic drop (V)"%(L*1e6))
    for fac in (100,1):
        for m in (10,20,40,90): print(" kinetics x%d, %d min:"%(fac,m),"; ".join("%s %.2f mAh/cm2 (%.2f M, %.3f V, %s)"%((p,)+run(m,p,fac)) for p in ("metal","graded","reversed")),flush=True)

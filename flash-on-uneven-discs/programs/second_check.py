# Second check of the paper (1 January 2027), written independently of flash_fv.py. Method: Laplace transfer matrices + fixed Talbot inversion (layers, loss),
# cosine boundary elements in the Laplace domain (crack), Bessel modes (spot). No finite volumes, no matrix modes.
import numpy as np, sys, time, resource
from scipy.special import j0, jn_zeros
HC=1e-3; t00=time.time(); K0=0.138785; X=6*K0
def peak():
    p=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if p>280: print('STOP memory',p); sys.exit(9)
    return p
def talbot(F,t,N=28):
    t=np.atleast_1d(t).astype(float); r=2*N/5.0
    th=np.arange(1,N)*np.pi/N; cot=1/np.tan(th)
    d=np.concatenate([[r+0j], r*th*(cot+1j)]); sg=th+(th*cot-1)*cot
    w=np.concatenate([[0.5*np.exp(r)+0j], np.exp(r*th*(cot+1j))*(1+1j*sg)])
    s=d[None,:]/t[:,None]
    return (r/N/t)*np.real((w[None,:]*F(s)).sum(1))
# layers: list of (thickness,k,c) or ('R',rho). loss hf,hr at faces. rear temperature for unit heat at the front.
def Fl(layers,hf=0.,hr=0.):
    def F(s):
        S=np.zeros_like(s); T=np.ones_like(s); G=hf*np.ones_like(s)            # G = k T' (rising) for the solution v with v=1, kv'=hf v
        for L in layers:
            if L[0]=='R': T=T+L[1]*G; continue
            d,k,c=L; p=np.sqrt(s*c/k); z=p*d; e=np.exp(-2*z); ch,sh=(1+e)/2,(1-e)/2; S=S+z
            T,G=T*ch+G*sh/(k*p), T*k*p*sh+G*ch
        return np.exp(-S)/(G+hr*T)
    return F
def tot(layers):
    R=sum(l[1] if l[0]=='R' else l[0]/l[1] for l in layers); C=sum(0 if l[0]=='R' else l[0]*l[2] for l in layers); return R,C
def cross(t,y,lev):
    i=int(np.argmax(y>=lev)); return t[i-1]+(lev-y[i-1])*(t[i]-t[i-1])/(y[i]-y[i-1])
def trap(t,y): return float(((y[1:]+y[:-1])*np.diff(t)).sum()/2)
def shape(t,y,tail=0.0):   # y normalised, returns half/area ratio, pace, t_half, area
    th=cross(t,y,.5); A=trap(t,1-y)+tail
    return X*A/th,(cross(t,y,.8)-cross(t,y,.6))/(cross(t,y,.6)-cross(t,y,.2)),th,A
def grid(T,n=3000): return T*(np.arange(0,n+1)/n)**1.5
def curve(layers,hf,hr,T,n=3000):
    t=grid(T,n); y=np.zeros(n+1); y[1:]=talbot(Fl(layers,hf,hr),t[1:]); R,C=tot(layers); return t,y*C
ok=True
def chk(n,c,s=''):
    global ok; ok&=bool(c); print(('ok   ' if c else 'BAD  ')+n,s,flush=True)
U=[(1.,1.,1.)]
S=[(.05,.01,1.),(.9,1.,1.),(.05,.01,1.)]
g=lambda r:[(.5,1.,1.),('R',r),(.5,1.,1.)]
print('1 LAYERS no loss: half/steady area/steady ratio pace  (paper: 1 1 1 .91 | 4.10 4.47 .92 .76 | .88 .80 1.10 .99 | .801 .667 1.201 1.000)')
for nm,la in (('uniform',U),('skins',S),('glue 1',g(1.)),('glue 1000',g(1000.))):
    R,C=tot(la); t,y=curve(la,0,0,3*R*C); r,p,th,A=shape(t,y); print('   %-10s %.4f %.4f %.4f %.4f'%(nm,K0*R*C/th,R*C/6/A,r,p))
c=.4025; l1,l2=1/c/1.,(1/c)*(1/(1-2*c)); 
tt=np.linspace(.01,2,200001); m1=1/(2*c); y=1-m1*np.exp(-l1*2/2*tt)+(m1-1)*np.exp(-l2*tt)   # resistances 1 each, R=2
print('   three sheets %.4f (paper .7617)'%(K0*2/cross(tt,y,.5)))
print('2 LOSS at both faces, Bi=hd/k per face. ratio by (a) to observed maximum, (b) window 10 t_half, |norm by max|, (c) curve divided by its late exponential; half value too high; pace a c')
def lossy(la,hf,hr,quiet=False):
    R,C=tot(la); t,y=curve(la,hf,hr,3*R*C,1500)
    i=int(np.argmax(y)); ym=y[i]; yn=y/ym; th=cross(t,yn,.5)
    a=X*trap(t[:i+1],1-yn[:i+1])/th; pa=(cross(t,yn,.8)-cross(t,yn,.6))/(cross(t,yn,.6)-cross(t,yn,.2))
    w=t<=10*th; b=X*trap(t[w],1-yn[w])/th
    ta=2.2*R*C; q=talbot(Fl(la,hf,hr),np.array([ta,ta*1.2]))*C; lam=np.log(q[0]/q[1])/(.2*ta); B=q[0]*np.exp(lam*ta)
    yc=y*np.exp(lam*t)/B; w=t<=ta; rc,pc,thc,Ac=shape(t[w],yc[w])
    return a,b,rc,K0*R*C/th,K0*R*C/thc,pa,pc
for nm,la in (('uniform',U),('glue 1',g(1.)),('glue 1000',g(1000.))):
    for B in (.01,.02,.05,.1,.3):
        h=B if nm!='glue 1000' else B/1001.
        print('   %-9s Bi %.2f  a %.3f  b %.3f  c %.4f  half/true %.3f corrected %.3f pace %.3f %.3f'%((nm,B)+lossy(la,h,h)))
lo,hi=.001,.1
for _ in range(25):
    mid=(lo+hi)/2; lo,hi=(mid,hi) if lossy(U,mid,mid)[1]<1.2014 else (lo,mid)
for W in (20.,):
    def bw(B):
        t,y=curve(U,B,B,3.2,1500); yn=y/y.max(); th=cross(t,yn,.5); w=t<=W*th; return X*trap(t[w],1-yn[w])/th
    a,b=.001,.1
    for _ in range(25):
        mid=(a+b)/2; a,b=(mid,b) if bw(mid)<1.2014 else (a,mid)
    print('   window %d: above Bi = %.4f'%(W,b))
print('   uniform disc, window 10 t_half, normalised by the maximum: false alarm above Bi = %.4f per face'%hi)
rng=np.random.default_rng(5); M=np.zeros((120,7))
for j in range(120):
    n=rng.integers(2,6); la=[]
    for i in range(n):
        la.append((rng.uniform(.05,1),10**rng.uniform(-1.5,1),10**rng.uniform(-1.5,1)))
        if rng.random()<.5 and i<n-1: la.append(('R',10**rng.uniform(-2,1.5)))
    R,_=tot(la); h=10**rng.uniform(-2,.5,2)/R; M[j]=lossy(la,h[0],h[1])
chk('120 random layered discs with loss: (c) keeps both tests',M[:,2].max()<1.2024 and M[:,6].max()<1.003,'max ratio a %.3f b %.2f c %.4f; max pace a %.3f c %.4f; min corrected half/steady %.3f'%(M[:,0].max(),M[:,1].max(),M[:,2].max(),M[:,5].max(),M[:,6].max(),M[:,4].min()))
print('3 PULSE of length w*t_half: ratio with time from the start | from the centre of gravity')
for nm,la in (('uniform',U),('glue 1000',g(1000.))):
    R,C=tot(la); T=2.5*R*C; n=6000; t=np.linspace(0,T,n+1); y=np.zeros(n+1); y[1:]=talbot(Fl(la),t[1:])*C; th=cross(t,y,.5); cum=np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2)*T/n])
    out=[]
    for w in (.1,.3,1.):
        W=w*th; z=(cum-np.interp(t-W,t,cum,left=0))/W; a=shape(t,z); e=np.zeros(n+1); q=np.exp(-T/n/(W/2))
        for i in range(1,n+1): e[i]=e[i-1]*q+(1-q)*(y[i]+y[i-1])/2
        b=shape(t,e); out.append('w %.1f rect %.3f|%.3f exp %.3f|%.3f'%(w,a[0],X*(a[3]-W/2)/(a[2]-W/2),b[0],X*(b[3]-W/2)/(b[2]-W/2)))
    print('   %-9s '%nm+'; '.join(out))
print('4 PLATEAU error and cut, uniform disc')
t,y=curve(U,0,0,4.,6000); th=cross(t,y,.5)
for W in (5,10,20):
    w=t<=W*th; f=lambda d:shape(t[w],y[w]/(1+d))[0]; lo,hi=0,.2
    for _ in range(30): mid=(lo+hi)/2; lo,hi=(mid,hi) if f(mid)<1.2014 else (lo,mid)
    print('   window %2d t_half: plateau 1%% too high -> ratio %.3f; false alarm from %.1f%%; cut there and normalised to last value %.3f'%(W,f(.01),100*hi,shape(t[w],y[w]/y[w][-1])[0]))
print('5 LIGHT absorbed in depth 1/beta, uniform disc: ratio, half/true, value at t=0+')
nn=np.arange(1,400)
for be in (100,30,10,5,3):
    gn=be**2*(1-(-1.)**nn*np.exp(-be))/(be**2+(nn*np.pi)**2)/(1-np.exp(-be)); t=grid(1.5,3000)
    y=1+2*((-1.)**nn*gn*np.exp(-np.outer(t[1:],(nn*np.pi)**2))).sum(1); y=np.concatenate([[max(0,be*np.exp(-be)/(1-np.exp(-be)))],y]); r=shape(t,y); print('   beta d %3d: %.3f %.3f pace %.3f y0 %.3f'%(be,r[0],K0/r[2],r[1],y[0]))
print('   two lumps, share f of the light lands in the rear lump: '+'; '.join('f %.2f ratio %.3f'%(f,X*(1-2*f)/np.log(2*(1-2*f))) for f in (0,.01,.02,.05)))
print('5b correction from two times of the same curve (Clark-Taylor form, K=-.3461467+.361578x-.06520543x^2, x=t75/t25): x, K/.13879, corrected/true; Cowan V(5th)/V(th)')
for nm,la in (('uniform',U),('skins',S),('glue 1',g(1.)),('glue 1000',g(1000.))):
    R,C=tot(la); t,y=curve(la,0,0,3*R*C); x=cross(t,y,.75)/cross(t,y,.25); K=-.3461467+.361578*x-.06520543*x*x; th=cross(t,y,.5); print('   %-9s %.3f %.3f %.3f  %.4f'%(nm,x,K/.13879,K*R*C/th,2*np.interp(5*th,t,y)))
print('6 SPOT on a uniform disc, diameter/thickness q; beam 1+e(2r^2-1) (edge brighter by e, centre weaker by e), detector at the centre: ratio, half/true')
mu=jn_zeros(1,60); rr=(np.arange(4000)+.5)/4000
def beam(f): 
    f=f/(2*(f*rr).mean()); return np.array([2*(f*j0(m*rr)*rr).mean()/j0(m)**2 for m in mu])
for q in (4,6,10):
    for e in (.02,.05,.1):
        b=beam(1+e*(2*rr**2-1)); t=grid(40*K0 if q<10 else 14.,3000); V1=np.zeros(3001); V1[1:]=talbot(Fl(U),t[1:])
        lat=lambda t:1+(b*np.exp(-np.outer(t,(2*mu/q)**2))).sum(1); y=V1*lat(t); r=shape(t,y); print('   q %2d e %.2f: %.3f %.3f pace %.3f'%(q,e,r[0],K0/r[2],r[1]),end=';')
    print()
for q,a in ((6,.9),(6,.7),(10,.7)):
    b=beam((rr<a)*1.); t=grid(10*K0,2000); V1=np.zeros(2001); V1[1:]=talbot(Fl(U),t[1:]); y=V1*(1+(b*np.exp(-np.outer(t,(2*mu/q)**2))).sum(1)); i=int(np.argmax(y)); yn=y/y[i]; r=shape(t,yn); print('   spot radius %.1f of the disc, q %d, centre: norm by max, window 10 t_half: %.3f, to the maximum %.3f, half/true %.3f'%(a,q,r[0],shape(t[:i+1],yn[:i+1])[0],K0/r[2]))
print('7 CRACK at half depth, strip 16 d wide, boundary elements; paper .25: 1.01 .13 8.04 5.90 | .6: .13 .023 5.57 2.79 (finer .129)')
def crack(sh,hc=0.,W=16.,Mx=320):
    N=6*Mx; n=np.arange(N); ka=n*np.pi/W; h=W/Mx; x=(np.arange(Mx)+.5)*h; x=x[x>sh*W] if hc==0 else x; m=len(x); dg=np.where(x>sh*W,0.,1/hc if hc else 0.)
    P=np.cos(np.outer(x,ka))*np.sinc(ka*h/2/np.pi); P*=np.sqrt(np.where(n==0,1.,2.)/W*h)   # orthonormal cells
    o=np.ones(m)*np.sqrt(h)
    qp=np.linalg.solve((P*(2*np.where(n==0,.5,np.tanh(ka/2)/np.where(n==0,1,ka))))@P.T+np.diag(dg),o); kp=(qp@o)/W
    def F(s):
        out=np.empty(s.shape,complex)
        for i,z in np.ndenumerate(s):
            p=np.sqrt(z+ka**2); e=np.exp(-p); Zc=(1+e)/(1-e)/p; src=1/(p[0]*np.sinh(p[0]/2))
            Km=(P*(2*Zc))@P.T+np.diag(dg); qv=np.linalg.solve(Km,o*src); out[i]=(qv@o)/W*src
        return out
    return F,kp
for sh,hc in ((.25,0),(.6,0),(.25,HC),(.6,HC)):
    F,kp=crack(sh,hc); eps=np.array([2e-4,1e-4]); d=1/eps-np.real(F(eps+0j)); A=2*d[1]-d[0]
    f=lambda t:float(talbot(F,np.array([t]),14)[0])
    def inv(lev):
        lo,hi=1e-2,400.
        for _ in range(24): mid=np.sqrt(lo*hi); lo,hi=(mid,hi) if f(mid)<lev else (lo,mid)
        return np.sqrt(lo*hi)
    tv=[inv(v) for v in (.2,.5,.6,.8)]; print('   conductance in the crack %g, share %.2f: half/plates %.3f area/plates %.4f ratio %.2f pace %.2f  kp %.4f'%(hc,sh,K0/tv[1]/kp,1/(6*A)/kp,X*A/tv[1],(tv[3]-tv[2])/(tv[2]-tv[0]),kp),flush=True)
print('   same discs, curve cut at W half times and normalised to its last value: ratio, pace, last value')
for sh in (.25,.6):
    F,kp=crack(sh,HC,Mx=200); f=lambda t:float(talbot(F,np.array([t]),14)[0]); lo,hi=1e-2,400.
    for _ in range(22): mid=np.sqrt(lo*hi); lo,hi=(mid,hi) if f(mid)<.5 else (lo,mid)
    out=[]
    for W in (5,10,40):
        t=grid(W*hi,90); y=np.array([0]+[f(x) for x in t[1:]]); q=shape(t,y/y[-1]); out.append('W %d: %.2f %.2f %.3f'%(W,q[0],q[1],y[-1]))
    print('   share %.2f  '%sh+'; '.join(out),flush=True)
print('8 loss read from two times of one curve: uniform disc with equal loss Bi at both faces, x=t75/t25 (to the maximum) and t_half')
def xt(la,B):
    R,C=tot(la); t,y=curve(la,B,B,3*R*C,2500); y=y/y.max(); return cross(t,y,.75)/cross(t,y,.25),cross(t,y,.5)
bs=[0,.01,.03,.1,.3,1,3,10,100]; tb=[xt(U,b) for b in bs]; print('   '+' '.join('%g:%.3f/%.4f'%(b,x,h) for b,(x,h) in zip(bs,tb)))
for nm,la in (('skins',S),('one skin',S[:1]+[(.95,1.,1.)]),('glue 1',g(1.)),('glue 1000',g(1000.))):
    R,C=tot(la); x,h=xt(la,0); xs=np.array([a for a,_ in tb]); hs=np.array([c for _,c in tb]); i=np.argsort(xs); k=np.interp(x,xs[i],hs[i]); b=np.interp(x,xs[i],np.array(bs)[i])
    print('   %-9s x %.3f reads as loss %s; half/steady raw %.2f after this correction %s'%(nm,x,'%.2f'%b if x<xs.max() else 'none fits',K0*R*C/h,'%.2f'%(k*R*C/h) if x<xs.max() else '-'))
print('9 the recipe as a laboratory does it: straight line through ln T between 6 and 10 half times, curve divided by it, integrated to 10 half times')
worst=0
def recipe(la,hf,hr,w0=6,w1=10):
    R,C=tot(la); t,y=curve(la,hf,hr,3*R*C,2500); th=cross(t,y/y.max(),.5); t=grid(w1*th,2500); y=np.zeros(2501); y[1:]=talbot(Fl(la,hf,hr),t[1:])
    w=t>=w0*th; a,b=np.polyfit(t[w],np.log(y[w]),1); z=y*np.exp(-a*t-b); q=shape(t,z); return q[0],q[1],K0*R*C/q[2]
for nm,la,sc in (('uniform',U,1.),('glue 1',g(1.),1.),('glue 1000',g(1000.),1/1001.),('skins',S,1.)):
    print('   %-9s '%nm+'; '.join('Bi %g: %.3f %.3f %.3f'%((B,)+recipe(la,B*sc,B*sc)) for B in (0,.01,.1,.3)))
Q=np.zeros((120,3)); rng=np.random.default_rng(6)
for j in range(120):
    n=rng.integers(2,6); la=[]
    for i in range(n):
        la.append((rng.uniform(.05,1),10**rng.uniform(-1.5,1),10**rng.uniform(-1.5,1)))
        if rng.random()<.5 and i<n-1: la.append(('R',10**rng.uniform(-2,1.5)))
    R,_=tot(la); h=10**rng.uniform(-2,0,2)/R; Q[j]=recipe(la,h[0],h[1])
chk('120 random layered discs with loss, recipe with the fitted line',Q[:,0].max()<1.2014 and Q[:,1].max()<1.01,'ratio %.3f to %.3f, pace to %.4f, half/steady from %.3f'%(Q[:,0].min(),Q[:,0].max(),Q[:,1].max(),Q[:,2].min()))
print('   other fit windows, loss .1: '+'; '.join('%s %s'%(nm,' '.join('%d-%d: %.3f'%(u,v,recipe(la,.1*sc,.1*sc,u,v)[0]) for u,v in ((2,4),(3,5),(5,10)))) for nm,la,sc in (('uniform',U,1.),('glue 1',g(1.),1.),('glue 1000',g(1000.),1/1001.))))
print('   size for the bounds: R*C of the transformed disc / RC of the real one (proved: at most (1+beta)^2, beta = larger loss x resistance)')
wr=0
def slow(la,hf,hr):   # lowest mode by shooting on a fine ladder of thin slices, returns R'C'/(RC)
    sl=[]
    for l in la: sl+= [('R',l[1])] if l[0]=='R' else [(l[0]/60,l[1],l[2])]*60
    def go(lam):
        T,G=1.,hf; R1=C1=0.; lo=True
        for l in sl:
            if l[0]=='R': T2=T+l[1]*G; R1+=l[1]/(T*T2) if T2>0 else 0; T=T2
            else:
                d,k,c=l; G-=lam*c*d/2*T; T2=T+d/k*G; 
                if T2<=0: return 1e9,0,0
                R1+=d/k/(T*T2); C1+=c*d/2*(T*T+T2*T2); T=T2; G-=lam*c*d/2*T
            if T<=0: return 1e9,0,0
        return -(G+hr*T),R1,C1
    R,C=tot(la); a,b=0.,(hf+hr)/C
    for _ in range(70):
        m=(a+b)/2; a,b=(m,b) if go(m)[0]<0 else (a,m)
    _,R1,C1=go(a); return R1*C1/(R*C)
print('   uniform .1: %.4f, .3: %.4f; glue 1 .1: %.4f'%(slow(U,.1,.1),slow(U,.3,.3),slow(g(1.),.1,.1)))
q=[];rng=np.random.default_rng(7)
for j in range(150):
    n=rng.integers(1,6); la=[]
    for i in range(n):
        la.append((rng.uniform(.05,1),10**rng.uniform(-1.5,1),10**rng.uniform(-1.5,1)))
        if rng.random()<.5 and i<n-1: la.append(('R',10**rng.uniform(-2,1.5)))
    R,_=tot(la); q.append(slow(la,.1/R,.1/R if j%2 else 0.))
chk('150 random layered discs, beta .1: transformed RC / RC at most 1.21',max(q)<=1.21 and min(q)>=1/1.21,'%.4f to %.4f'%(min(q),max(q)))
print('11 RIM: uniform disc, diameter/thickness q, loss b=hd/k at rim and faces, curve divided by its exact late exponential: ratio centre | whole face')
from scipy.special import j1
from scipy.optimize import brentq
def rim(q,b,faces=True):
    B=b*q/2; z0=np.concatenate([[1e-9],jn_zeros(1,40)]); z1=jn_zeros(0,41); m=np.array([brentq(lambda u:u*j1(u)-B*j0(u),a,c) for a,c in zip(z0,z1)])
    cc=2*j1(m)/(m*(j0(m)**2+j1(m)**2)); av=cc*2*j1(m)/m; lam=(2*m/q)**2; t=grid(14.,4000); V=np.zeros(4001); V[1:]=talbot(Fl(U,b,b) if faces else Fl(U),t[1:])
    a=talbot(Fl(U,b,b) if faces else Fl(U),np.array([2.,3.])); l=np.log(a[0]/a[1]); V=V*np.exp(l*t)/(a[0]*np.exp(2*l)); o=[]
    for w in (cc,av): o.append(shape(t,V*(w/w[0]*np.exp(-np.outer(t,lam-lam[0]))).sum(1))[:2])
    return '%.3f (%.3f) | %.3f (%.3f)'%(o[0]+o[1])
for q_ in (4,6,10): print('   q %2d  '%q_+'; '.join('b %g: %s'%(b,rim(q_,b)) for b in (.01,.02,.05)))
print('10 the 20-60-80 rule alone, uniform disc: plateau too high by 1 3 10 per cent: '+' '.join('%.3f'%shape(*(lambda t,y:(t,y/(1+d)))(*curve(U,0,0,4.,4000)))[1] for d in (.01,.03,.1)))
print('12 the recipe on delaminated discs (16 d wide): line fitted from w0 to w1 half times, divided, area to w1: ratio, pace, slope of the line per half time')
print('   (a loss in proportion to the local heat capacity only tilts the line, so the divided curve is the same with it)')
for sh in (.1,.25,.4,.6):
    F,kp=crack(sh,HC,Mx=160); f=lambda t:float(talbot(F,np.array([t]),14)[0]); out=[]
    t0=np.geomspace(1e-2,3e3,150); y0=np.array([f(x) for x in t0]); th=cross(t0,y0,.5)
    for a_,b_ in ((6,10),(12,20),(30,50)):
        # half time as the laboratory sees it: from the value at the end of the window
        h=th
        for _ in range(8): h=np.interp(.5*np.interp(b_*h,t0,y0),y0,t0)
        t=grid(b_*h,4000); y=np.interp(t,np.concatenate([[0],t0]),np.concatenate([[0],y0])); w=t>=a_*h; m,c=np.polyfit(t[w],np.log(y[w]),1); z=y*np.exp(-m*t-c)
        q=shape(t,z); out.append('%d-%d: %.2f %.2f %+.4f'%(a_,b_,q[0],q[1],m*h))
    print('   share %.2f  '%sh+'; '.join(out)+'  | no division, whole curve %.2f'%(X*trap(t0,1-y0)/th),flush=True)
print('CONTROLS that must fail')
r=[shape(*curve(g(1000.),0,0,3003.))[0]<=1.15, lossy(U,.1,.1)[1]<=1.2014, ]
print('   ratio<=1.15 for layers:',r[0],'| uncorrected loss Bi .1 in window 10 keeps 1.2014:',r[1]); chk('controls fail',not(r[0] or r[1]))
print('SECOND CHECK PASSED' if ok else 'SECOND CHECK FAILED','peak %.0f MB %.0f s'%(peak(),time.time()-t00))
sys.exit(0 if ok else 1)

# Set one, tables (floating point). Units hbar = k_B = J = 1. All formulas are those of Section 7 of the paper.
# usage: python3 one_tables.py            evaluates everything at the parameters in parameters.txt
#        python3 one_tables.py search     looks for good parameters again and prints lines for parameters.txt (minutes)
import math, os, resource, sys
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); W3=0.2527310099   # W3: integral of 1/eps over the zone, d = 3 (half of Watson's 0.5054620197)
TS=ts=np.concatenate([np.geomspace(1e-6,.0004,60),np.linspace(.0005,.05,1001),np.linspace(.0505,.9995,1899)])
def b0(x):                                                          # x = U/T; tanh(y)/y with y tanh y = x/4
    lo,hi=0.0,x/4+2
    for _ in range(200):
        m=(lo+hi)/2
        lo,hi=(m,hi) if m*math.tanh(m)<x/4 else (lo,m)
    return math.tanh(lo)/lo
_g={}
def green(d,L,M):                                                   # D_{B'}^{-1}(x,x), B' = 2M layers, x in layer floor(M/2): cosh form, transverse modes
    if (d,L,M) in _g: return _g[d,L,M]
    l=2*M; x=(l-M)//2; m=np.arange(1,l); tot=((2/l)*np.cos(np.pi*m*(x+.5)/l)**2/(4*np.sin(np.pi*m/(2*l))**2)).sum()
    k=np.arange(L//2+1); w=np.full(L//2+1,2.); w[0]=1; w[-1]=1; e1=4*np.sin(np.pi*k/L)**2
    def part(e,we):
        q=2*np.arcsinh(np.sqrt(e)/2); return (we*(1+np.exp(-q*(2*x+1)))*(1+np.exp(-q*(2*l-2*x-1)))/(2*np.sinh(q)*(1-np.exp(-2*q*l)))).sum()
    if d==2: tot+=part(e1[1:],w[1:])
    else:
        tot+=part(e1[1:],w[1:])
        for i in range(1,L//2+1): tot+=w[i]*part(e1[i]+e1,w)
    _g[d,L,M]=tot/L**(d-1); return _g[d,L,M]
def G(d,L,M):                                                       # above 3000: extrapolation in 1/L from L = 750, 1500, 3000 (d = 3, M = L/2 only)
    if d==2 or L<=3000: return green(d,L,M)
    assert 2*M==L
    a,b,c=(green(3,z,z//2) for z in (750,1500,3000)); r1,r2=2*b-a,2*c-b; g3=(4*r2-r1)/3; return g3-(g3-c)*3000/L
def kap(x,b,c):                                                     # kappa(x), c = T G/J, maximum over t on a grid (every t gives a valid bound)
    A=(b-x*x)/2
    if A<=c: return 0.
    v=math.sqrt(A)-np.sqrt(c/(1-ts)); return float((ts*np.where(v>0,v,0)**2).max())
def lse(a): m=max(a); return m+math.log(sum(math.exp(z-m) for z in a))
def filt(N,M,qs):                                                   # C_q = - sum ln(1 - q S(p)), exact for small N, else modes up to a cut and an upper bound for the rest
    m=np.arange(1,min(N//2,40*(N//M+1))+1); p=2*np.pi*m/N; S=(np.sin(M*p/2)/(M*np.sin(p/2)))**2; w=np.full(len(m),2.); full=len(m)==N//2
    if full and N%2==0: w[-1]=1
    rest=0 if full else max(0.,N/M-1-(w*S).sum()); return {q:float(-(w*np.log1p(-q*S)).sum()+q*rest/(1-q*.01)) for q in qs}
class Ring:
    def __init__(s,d,U,T,L,nu,k=1):
        s.d,s.U,s.T,s.L,s.nu,s.k=d,U,T,L,nu,k; s.N=N=nu*L; s.V=N*L**(d-1); s.B=L**d/2; s.Gam=2*L**d*math.sin(math.pi/L)**2; s.b=b0(U/T); s.c=T*G(d,L,L//2)
        s.s=s.b-2*s.c; s.Th=s.V*(math.log(1+math.sqrt(4*math.pi*T/U))+d/T); s.sh=math.pi*k*L/(2*N)
    def Tw(s,w): return 2*s.L**(s.d-1)*s.N*math.sin(math.pi*w/s.N)**2
    def small(s,a): return -s.Gam/s.T*kap(a,s.b,s.c)                   # ln of the exponential in (6.3), one slab
    def lnheavy(s,e): return math.log(2)-e*e*s.L**s.d*s.T/(4*s.U)
    def p0(s,a3,e3,q,M,C=None):                                         # lower bound for P(w = 0, m >= a3), slabs of L/2 to M layers
        L,N,d,T=s.L,s.N,s.d,s.T
        if not(a3>8/L and a3-e3>4/L and 2*M<=N and 2*M>=L): return 0.
        cM=T*(green(d,L,M) if 2*M>L else G(d,L,M)); gM=4*M*L**(d-1)*math.sin(math.pi/(2*M))**2/T
        bad=N*(M-L//2+1)*math.exp(min(5,lse([-gM*kap(a3+e3,s.b,cM),s.lnheavy(e3)]))); C=filt(N,M,[q])[q] if C is None else C; sm=0.
        for w in range(1,N//4):
            z=C-q*(a3-e3)**2*s.Tw(w)/T
            if z>5: return 0.
            sm+=2*math.exp(z)
            if z<-60: break
        return 1-bad-sm
    def life(s,a3,lnp0,de,ep,thermal=False,target=.01):                 # (ln P_Z, ln p_k, defect at 0, log10 t)
        L,U,T=s.L,s.U,s.T; a1=4/L+de
        if not thermal and not(a3-s.sh>=a1 and a3-s.sh>4/L+2*math.pi*s.k/s.N): return None
        lP=math.log(s.N)+lse([s.small(a1+de+ep),s.lnheavy(ep)]); lp=0. if thermal else lnp0-s.Tw(s.k)/T
        if lP-lp>-3: return None
        l2=1/(de*de*s.B); e0=math.exp(lP-lp)+math.exp(.5*(math.log(U*l2/(4*T))+lP-lp))
        if e0>=target: return None
        lr=lP-lp+.5*math.log(l2*(8*T*U*(1-lP+s.Th)+4*U*U*l2)); return lP,lp,e0,(math.log(target-e0)-lr)/math.log(10)
    def current(s,lnp0,al,e,q,C=None):                                  # lower and upper bound for the mean current of sigma_k in units of J L^(d-1) sin(2 pi k/N)
        L,N,T,k=s.L,s.N,s.T,s.k; a=al-s.sh; lpk=lnp0-s.Tw(k)/T
        if not(a-e>4/L and a>4/L+2*math.pi*k/N): return None
        lf=math.log(N)+lse([s.small(al+e),s.lnheavy(e)]); ee=.01+math.exp(min(50,lf-lpk))
        if ee>=1: return None
        C=filt(N,L//2,[q])[q] if C is None else C; lY=min(0,lse([C-q*(a-e)**2*s.Tw(2*k)/T,math.log(N)+s.lnheavy(e)])); sn=math.sin(2*math.pi*k/N); n2=N*L**(s.d-1)*sn*sn
        return ((1-ee)*(-lY)*T-T*math.log(2)-s.Tw(k)+T*lpk)/n2,(s.Tw(k)-T*lpk)/n2
QS=(.1,.2,.3,.4,.5,.6,.7,.8,.9,.95,.98); EP=(.0005,.001,.002,.005,.01,.02,.03,.04,.06,.08,.12,.16,.2,.25,.3)
def best_life(R):
    M=R.L//2; tab={}
    while 2*M<=R.N and M<=8*R.L:
        C=filt(R.N,M,QS)
        for a3 in np.arange(.04,.98,.02):
            if a3**2>=R.b: break
            for e3 in EP:
                for q in QS:
                    p=R.p0(a3,e3,q,M,C[q])
                    if p>.05 and (a3 not in tab or p>tab[a3][0]+1e-9): tab[a3]=(p,e3,q,M)
        M*=2
    best=None
    for a3,(p,e3,q,M) in tab.items():
        for de in (.001,.002,.005,.01,.02,.03,.05,.07,.1,.14,.2):
            for ep in EP+(.35,.4):
                r=R.life(a3,math.log(p),de,ep)
                if r and (best is None or r[3]>best[0]): best=(r[3],round(float(a3),4),e3,q,M,de,ep)
    return best
def best_thermal(R):
    return max(((r[3],de,ep) for de in (.001,.002,.005,.01,.02,.03,.05,.07,.1,.14,.2) for ep in EP+(.35,.4) for r in [R.life(1,0.,de,ep,True)] if r),default=None)
def best_current(R,lnp0,step=.01):
    C=filt(R.N,R.L//2,QS); best=None
    for al in np.arange(.04,.99,step):
        for e in EP:
            for q in QS:
                r=R.current(lnp0,al,e,q,C[q])
                if r and (best is None or r[0]>best[0]): best=(r[0],round(float(al),4),e,q)
    return best
def even(x): return 2*math.ceil(x/2)
def nu2(d,T,L): return math.ceil(2*math.pi**2*L**(d-2)/T)              # N/L with T_1 <= T: several windings have weight in the thermal state
if __name__=='__main__':
    if sys.argv[1:]==['search']:
        rows=[(3,.1,.1,20,30),(3,.1,.1,60,50),(3,.1,.25,100,60),(3,.1,.5,400,100),(3,1,.5,1000,150),(2,.01,.01,100,20),(2,.01,.01,1000,20),(2,.001,.02,100,20)]
        empty=[(3,3,.5,1000,300),(3,1,1,1000,600),(2,.02,.02,1000,20),(2,.03,.03,1000,20),(2,.001,.03,100,20),(2,.001,.03,100,60),(2,.001,.03,1000,60)]
        for r in rows+empty:
            R=Ring(*r); b=best_life(R); 
            if b is None: print('EMPTY',*r,flush=True); continue
            lnp0=math.log(R.p0(*b[1:5])); c=best_current(R,0.,.02 if r[3]>=1000 else .01); T2=best_thermal(Ring(*r[:4],nu2(r[0],r[2],r[3])))
            print('ROW',*r,*b[1:],*(c[1:] if c else ('-','-','-')),*(T2[1:] if T2 else ('-','-')),'#',b[0],math.exp(lnp0),c and c[0],T2 and T2[0],flush=True)
        for T in (.01,.02,.03,.04,.05,.07,.1):
            z=max(((t[0],L)+t[1:] for L in (20,30,40,60,100,200,400,1000) for t in [best_thermal(Ring(2,.001,T,L,nu2(2,T,L)))] if t),default=None); print('FILM',.001,T,z,flush=True)
        for U,T in ((.01,.05),(.1,.1),(.1,.25),(.1,.5)):
            hit=None; s0=b0(U/T)-2*T*W3
            for nu in (30,40,50,60,70,80,100,120,150,200,250,300,400,500,700,1000,1500,2000,3000):
                if hit and hit[0]<=nu*1e6: continue
                lo,hi=20,4*10**6                                     # bisection in L; the bound improves with L at fixed N/L
                def val(L):
                    R=Ring(3,U,T,L,nu); return best_current(R,-math.log(2),.02)
                v=val(hi)
                if not v or v[0]<=0: continue
                while hi/lo>1.03:
                    m=2*int(math.sqrt(lo*hi)/2); v=val(m)
                    if v and v[0]>0: hi=m
                    else: lo=m
                if hit is None or nu*hi**3<hit[0]: hit=(nu*hi**3,hi,nu)
            print('POS',U,T,hit,flush=True)
        sys.exit()
    # range: s_* = 0 at tanh(y)^2 = W3 U/2; window s_* > 1/2
    for U in (.5,1,2,3,4,5,6,7,7.5): y=math.atanh(math.sqrt(W3*U/2)); print('EDGE U=%g Tmax=%.5f'%(U,U/(4*y*math.tanh(y))))
    print('EDGE U=0 Tmax=%.5f'%(1/(2*W3)),'Umax=%.5f'%(2/W3))
    yy=np.linspace(1e-4,4,400001); sy=np.tanh(yy)/yy                    # on s_* = 1/2: T = (sy - 1/2)/(2 W3), U = 4 T y tanh y
    TT=(sy-.5)/(2*W3); UU=4*TT*yy*np.tanh(yy); i=UU.argmax(); y0=np.interp(-.5,-sy,yy); print('WINDOW Umax=%.4f at T=%.4f ; Tmax=%.4f ; smallest T/U=%.4f'%(UU[i],TT[i],1/(4*W3),1/(4*y0*math.tanh(y0))))
    for U in (.1,.5,1,1.5): h=np.sort(TT[:-1][(UU[:-1]-U)*(UU[1:]-U)<=0]); print('WINDOW U=%g from %.4f to %.4f'%(U,h[0],h[-1]))
    ts=np.linspace(5e-6,1-5e-6,199999)
    for U,T in ((.1,.1),(.1,.25),(.1,.5),(.1,.8),(.1,1),(1,.1),(1,.25),(1,.5),(1,1),(1,1.5),(1,1.8)):
        b=b0(U/T); c=T*W3; k0=kap(0,b,c); lo,hi=1.,1e9                   # smallest N/L for L -> infinity: life; positive bound for the current of sigma_1
        f=lambda v: kap(math.sqrt(.5)+math.pi/(2*v),b,c)*v>1
        if f(hi):
            while hi/lo>1+1e-7: m=math.sqrt(lo*hi); lo,hi=(lo,m) if f(m) else (m,hi)
        else: hi=float('nan')
        print('RATIO U=%g T=%g s=%.4f life=%.3f current=%.3f'%(U,T,b-2*c,1/k0,hi))
    ts=TS
    for l in open(os.path.join(HERE,'parameters.txt')):
        if l[0]=='#': continue
        z=l.split(); key=z[0]; x=[float(v) for v in z[1:]]
        if key=='ROW':
            d,L,nu,M=int(x[0]),int(x[3]),int(x[4]),int(x[8]); R=Ring(d,x[1],x[2],L,nu); p=R.p0(x[5],x[6],x[7],M); r=R.life(x[5],math.log(p),x[9],x[10]); n2=nu2(d,x[2],L)
            t=Ring(d,x[1],x[2],L,n2).life(1,0.,x[11],x[12],True); c=best_current(R,0.,.02); D=T1=R.Tw(1)/x[2]
            print('ROW %d %g %g %d %d | s=%.4f p0=%.4f lnp1=%.5f lnPZ=%.3f log10t1=%.3f | ratio2=%d log10t2=%.3f | current=%s'%(d,x[1],x[2],L,nu,R.s,p,r[1],r[0],r[3],n2,t[3],'none' if c is None else '%.4f'%c[0]),flush=True)
        elif key=='FILM':
            U,T,L=x[0],x[1],int(x[2]); n2=nu2(2,T,L); R=Ring(2,U,T,L,n2); print('FILM %g %g %d %d | s=%.4f log10t2=%.3f'%(U,T,L,n2,R.s,R.life(1,0.,x[3],x[4],True)[3]),flush=True)
        elif key=='CUR':
            U,T,L,nu=x[0],x[1],int(x[2]),int(x[3]); R=Ring(3,U,T,L,nu); p=R.p0(x[4],x[5],x[6],int(x[7])); r=R.life(x[4],math.log(p),x[8],x[9]); lo,up=R.current(math.log(p),x[10],x[11],x[12])
            print('CUR %g %g %d %d | sites=%.4g p0=%.4f log10t1=%.2f lower=%.4f upper=%.4f classical=%.3f limit=%.4f'%(U,T,L,nu,nu*float(L)**3,p,r[3],lo,up,2*math.pi*L/nu,2*(R.b-2*T*W3)-1),flush=True)
        elif key=='EMPTY':
            r=(int(x[0]),x[1],x[2],int(x[3]),int(x[4])); print('EMPTY %d %g %g %d %d | found=%s'%(*r,best_life(Ring(*r))),flush=True)
    U,T=[x for l in open(os.path.join(HERE,'parameters.txt')) if l.startswith('NOFILM') for x in map(float,l.split()[1:])]
    print('NOFILM %g %g | found=%s'%(U,T,max((t for L in (20,30,40,60,100,200,400,1000) for t in [best_thermal(Ring(2,U,T,L,nu2(2,T,L)))] if t),default=None)))
    for U,T in ((.1,.1),(.1,.5),(1,.5)):                                # equal sides, k = 1, h = s^2/25: ln n from 38 n^(1/2) <= y_2/8; L > n, and L > n^3
        s=b0(U/T)-2*T*W3; h=s*s/25; ln=304**2/(h*4*math.pi*(s-6*h)); print('CUBE U=%g T=%g lnn=%.4e log10L=%.4e cubed=%.4e'%(U,T,ln,ln/math.log(10),3*ln/math.log(10)))
    print('RESULT PASS maxrss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

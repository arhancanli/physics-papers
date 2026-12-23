# temperature_1.py: lower bounds of c(T), equation (2.9) of the paper, in ball arithmetic (Arb). Run with: S 48 followed by the temperatures.
#  loss(eps)=int w[F(1/E,2D0)+2F_c(1/E,2D0)(D_eps-D0)], linear in eps on a cell of eps (tangent of the concave F at D0; D0 fixed on the cell); w=(1-bE)^+
#  int (1/E) exact (Watson, Gamma functions); remainder: midpoint rule on (pi/n)^3 cells, error <= (h^2/24) sum_i sup|d_ii| cell by cell; Taylor models on bins of E.
#  b is chosen on each cell of eps by a floating-point search; the bound itself is certified for that b.
import sys,os,math,resource,numpy as np; 
from flint import arb,arb_series,ctx; ctx.prec=80
n=256; nb=2000; dE=12/nb; h=math.pi/n; r3=3*h*(1+1e-12); pi=arb.pi()
W3=arb(6).sqrt()/(32*pi**3)*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()/6
up=lambda x:np.nextafter(float(x.upper()),math.inf); lo=lambda x:np.nextafter(float(x.lower()),-math.inf); ab=lambda x:max(abs(up(x)),abs(lo(x)))
e1=2-2*np.cos(np.pi*(np.arange(n)+.5)/n); m0=np.zeros(nb); m1=np.zeros(nb); m2=np.zeros(nb)
for i in range(n):
    E=(e1[i]+e1[i:,None]+e1[None,i:]).ravel(); jj=np.arange(i,n); J=np.repeat(jj,len(jj)); K=np.tile(jj,len(jj)); s=J<=K; E=E[s]; J=J[s]; K=K[s]
    mu=np.where((J==i)&(K==i),1,np.where((J==i)|(J==K),3,6)).astype(float); b=np.minimum((E/dE).astype(int),nb-1); d=E-(b+.5)*dE
    m0+=np.bincount(b,mu,nb); m1+=np.bincount(b,mu*d,nb); m2+=np.bincount(b,mu*d*d,nb)
assert m0.sum()==n**3; m0/=n**3; m1/=n**3; m2=m2/n**3*(1+1e-9)+1e-18
zc=[(-1)**m*2*arb(2*m+2).zeta()/pi**(2*m+2) for m in range(40)]
def hder(y,k=4):      # h(y)=(sqrt y coth sqrt y-1)/y=2 sum 1/(y+pi^2 n^2) and its derivatives 0..3
    if y<arb(.7): 
        assert y>-arb(.1); s=arb_series([y,1],k); a=arb_series([zc[-1]],k)
        for m in range(38,-1,-1): a=a*s+zc[m]
        a=a.coeffs(); a=[x+arb(0,1e-25) for x in a]+[arb(0)]*(k-len(a))
    else:
        s=arb_series([y,1],k); t=s.sqrt(); e=(-2*t).exp(); a=((t*(1+e)/(1-e)-1)/s).coeffs()
    return [a[j]*math.factorial(j) for j in range(k)]
def comp(f,Y): return [f[0],f[1]*Y[1],f[1]*Y[2]+f[2]*Y[1]*Y[1]/2]
def ser(l,k=3): c=l.coeffs(); return c+[arb(0)]*(k-len(c))
def cell(T,b,ea,eb,D0f,mode):
    # returns lower bound of min over eps in [ea,eb] of 1/2-3b(1-eps)-loss, and lower bound of kappa=int w H'(y0) C
    T_=arb(str(T)); b_=arb(b); kink=1/b if b>1/12 else 99.; V=np.zeros((3,nb)); V1=np.zeros((3,nb)); S0=np.zeros((3,nb)); S1=np.zeros((3,nb)); S2=np.zeros((3,nb)); PP=np.zeros((3,nb)); U=lambda E:T_*(b_-1/E)
    def fun(x,ball):
        X=arb_series([x,1],3); C=1-X/6; D0=D0f(C); y=D0*X/(2*T_*T_); Y=ser(y)
        if ball: f1=hder(arb(lo(Y[0]))); f2=hder(arb(up(Y[0]))); f=[p.union(q) for p,q in zip(f1,f2)]
        else: f=hder(Y[0])
        g=[f[0]+Y[0]*f[1],2*f[1]+Y[0]*f[2],3*f[2]+Y[0]*f[3]]; hy=arb_series(comp(f,Y),3); gy=arb_series(comp(g,Y),3); out=[]; w=1-b_*X
        for e in (ea,eb):
            cmu=(4-6*e) if (mode=='R' or e>arb(4)/9) else 3*e
            if e is ea and mode=='S' and not (ea<arb(4)/9): cmu=4-6*e
            P=(D0*hy+(gy*(3*e+cmu*C-D0) if mode!='X' else 0))/(2*T_); out.append((w*P,P))
        P=-gy*C; out.append((w*P,P)); return out
    for j in range(nb):
        L,Hh=j*dE,(j+1)*dE; c=arb((j+.5)*dE); B=arb((j+.5)*dE,dE/2+1e-12)
        if L-r3<kink:
            a=fun(c,0); q=fun(B,1)
            for m in range(3):
                z=ser(a[m][0]); V[m,j]=up(z[0]); V1[m,j]=up(z[1]*arb(m1[j]))
                z=ser(q[m][0]); S0[m,j]=ab(z[0]); S1[m,j]=ab(z[1]); S2[m,j]=2*ab(z[2]); PP[m,j]=ab(ser(q[m][1])[0])
    win=int(math.ceil(r3/dE))+1; tot=np.zeros(3)
    from numpy.lib.stride_tricks import sliding_window_view as sw
    pad=lambda A:sw(np.pad(A,win,constant_values=0.),2*win+1).max(1)
    El=np.arange(nb)*dE; Eh=El+dE; Et=np.minimum(Eh+r3,12.); s2=np.where(Et<6,4*Et-Et**2/3,12.); er=h*h/24*(1+1e-9)
    for m in range(3):
        A1,A2,Ap=pad(S1[m]),pad(S2[m]),pad(PP[m]); smooth=(Et<=kink); beyond=(El-r3>=kink)
        t=np.where(smooth,m0*V[m]+V1[m]+.5*m2*S2[m]+m0*er*(s2*A2+6*A1),0.)
        cr=~smooth&~beyond; t=np.where(cr,m0*(b*np.maximum(kink-El+r3,0)*Ap+(T*np.maximum(b-1/Et,0) if m<2 else 0)),t)
        if m<2 and beyond.any():
            for j in np.nonzero(beyond)[0]:
                c=arb((j+.5)*dE); l_=max(El[j]-r3,1.); t[j]=up(arb(m0[j])*U(c)+arb(m1[j])*T_/c**2)+m0[j]*er*(12*2*T/l_**3+6*T/l_**2)   # U concave
        tot[m]=t.sum()+1e-9*(np.abs(t).sum()+1)
    res=[lo(arb('.5')-3*b_*(1-e)-T_*(W3-b_)-arb(tot[m])) for m,e in ((0,ea),(1,eb))]; return (min(res),-tot[2]) if mode!='X' else (min(res),-tot[2],up(T_*(W3-b_)+arb(tot[0])))   # X: loss itself with D=D0
def soft(A,B,d=None):
    if d is None: return lambda C:A+B*C
    return lambda C:(lambda D:(D+(D*D+4*arb(d)**2).sqrt())/2)(A+B*C)
eta=lambda x:-(1+x)/2*((1+x)/2).log()-(1-x)/2*((1-x)/2).log()
eU=arb(12).sqrt()/6+arb(0,1e-20)
def table(mode,items,nc):
    F=F_
    for T,b in items:
        T_=arb(str(T))
        if mode=='R': e0=max(0.,lo(arb('.5')-T_*arb(2).log()/3))
        else:
            x,m=F.elo_new(T); x-=1e-6; X,M=arb(x),arb(m); assert 3*X+T_*eta(X)<max(arb('1.5'),3*M*M/2+T_*eta(M),key=lambda r:lo(r)) and T_*((1+X)/(1-X)).log()/2<3; e0=x
        g=np.linspace(e0,up(eU),nc+1); g=np.unique(np.append(g,4/9)) if e0<4/9 else g; worst=(9,);kk=9
        for u,v in zip(g[:-1],g[1:]):
            c=(u+v)/2; right=u>=4/9; ea=arb(4)/9+arb(2)**-70 if (u==4/9) else arb(u); eb=arb(4)/9-arb(2)**-70 if v==4/9 else arb(v)
            if u==4/9: ea=arb(4)/9
            if v==4/9: eb=arb(4)/9
            mu=4-6*c if (mode=='R' or right) else 3*c; bb=b if mode=='R' else float('%.4f'%F.bestb(T,c)); D0=soft(arb(3*c),arb(mu),.05 if (mode=='R' and mu>3*c-.05) else None) if mu!=3*c else soft(arb(3*c),arb(3*c))
            r,k=cell(T,bb,ea,eb,D0,mode); assert k>-1e-5 if (mode=='S' and mu==3*c) else k>0,('kappa',T,c,bb,k)
            if r<worst[0]: worst=(r,c,bb)
            kk=min(kk,k)
        print('%s T=%.2f : c >= %.5f  (worst cell eps~%.3f, beta %.4f; range of eps from %.4f; kappa >= %.5f)'%(mode,T,*worst,e0,kk),flush=True)
        assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<6e8
class F_: pass
def _float():
    import numpy as np
    from scipy.optimize import minimize_scalar,brentq
    W3=0.25273100985866300; n=64; e1=2-2*np.cos(np.pi*(np.arange(n)+.5)/n); E=(e1[:,None,None]+e1[None,:,None]+e1[None,None,:]).ravel(); hist,ed=np.histogram(E,3000,(0,12)); s=np.bincount(np.minimum((E/.004).astype(int),2999),E,3000); ok=hist>0; m=hist[ok]/n**3; E=s[ok]/hist[ok]; C=1-E/6
    def hh(y): t=np.sqrt(np.maximum(y,1e-12)); return np.where(y<1e-3,1/3-y/45,(t/np.tanh(t)-1)/np.maximum(y,1e-12))
    def val(T,b,x):
        D=3*x+min(3*x,4-6*x)*C; return .5-3*b*(1-x)-T*(W3-b)-(m*(np.maximum(1-b*E,0)*D*hh(D*E/2/T/T)/2/T+T*np.maximum(b-1/E,0))).sum()
    def bestb(T,x): o=minimize_scalar(lambda b:-val(T,b,x),bounds=(0,.16),method='bounded',options=dict(xatol=1e-4)); return o.x if -o.fun>val(T,0.,x) else 0.
    eta=lambda x:-(1+x)/2*np.log((1+x)/2)-(1-x)/2*np.log((1-x)/2) if x<1 else 0.
    def elo_new(T):
        ms=np.linspace(.5,1,20001)[:-1]; v=1.5*ms*ms-T*((1+ms)/2*np.log((1+ms)/2)+(1-ms)/2*np.log((1-ms)/2)); m=ms[v.argmax()]; g=max(1.5,v.max()); return brentq(lambda x:3*x+T*eta(x)-g,0,.9999),m
    F_.elo_new=staticmethod(elo_new); F_.bestb=staticmethod(bestb)
_float()
if __name__=='__main__':
    print('W3',W3); mode=sys.argv[1]; nc=int(sys.argv[2]); it=[(float(x.split(':')[0]),float(x.split(':')[1]) if ':' in x else None) for x in sys.argv[3:]]; table(mode,it,nc); print('RESULT temperature_1 done')

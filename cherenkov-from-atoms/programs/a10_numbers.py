# constants and numbers of Section 10: kappa_b from real space, S3 and S_slab, slices with the full unreduced response, range limits, example
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi,sqrt,log,exp
import bound
from crystal import Crystal,ghball,lat
def S3(r0):                           # sum over |G|<=2 pi 24, layer by layer; the rest is below 1e-4
    r=np.arange(-24,25); X,Y=np.meshgrid(r,r); t=0
    for z in r:
        q=(X*X+Y*Y+z*z).ravel(); q=2*pi*np.sqrt(q[(q>0)&(q<=576)]); t+=(ghball(q*r0)**2/q**3).sum()
    return t
def Cb(b,r0,P=150.):
    n=int(P)+2; r=np.arange(-n,n+1); X,Y=np.meshgrid(r-b[0],r-b[1]); d2=(X*X+Y*Y).ravel(); d2=d2[d2<(P+1)**2]; x2=d2/r0**2
    m=np.where(x2<1,1-np.clip(1-x2,0,None)**1.5,1.); s=0; Ps=np.linspace(P-15,P,200)     # mean over the cut-off radius
    val=m*m/np.maximum(d2,1e-12); o=np.argsort(d2); c=np.cumsum(val[o]); return np.mean([c[np.searchsorted(d2[o],p*p)-1]-2*pi*log(p) for p in Ps])
gE=0.5772156649
for r0 in (.3,.2):
    for b in ((.5,.5),(.3,.1),(0,0)): print(f'r0={r0} path {b}: kappa_b = 2 exp(-gamma_E + C_b/2pi) = {2*exp(-gE+Cb(np.array(b),r0)/(2*pi)):.4f}')
def Sslab(r0,d0=sqrt(4*pi*pi-.25)):   # packing bound: projected points at mutual distance >= d0
    r=np.linspace(d0,d0+100/r0,100001); x=r*r0; gm=np.minimum(1,3*np.sqrt(1+x*x)/x**3); h=gm**2/r**2; return ((8*r/d0**2+4/d0)*h).sum()*(r[1]-r[0])+8*h[0]
from crystal import lat as _l
for r0 in (.5,.4,.2,.1): print(f'r0={r0}: S3={S3(r0):.4f}  S_slab <= {Sslab(r0):.3f}')
# slices c=K.vh, any direction, any G: D_G from the unreduced response
rng=np.random.default_rng(7); cr=Crystal(.2,12); n=1.5; ainv=4*pi/3+4*pi/(n*n-1); w=.1; v=.6; mxr=0; rat=[]
for _ in range(14):
    vh=rng.normal(size=3); vh/=np.linalg.norm(vh); g=2*pi*rng.integers(-2,3,3)
    if not g.any(): continue
    c=rng.uniform(-.95,.95)*n*w; a=np.cross(vh,[.3,.5,.81]); a/=np.linalg.norm(a); b=np.cross(vh,a); D=0; na=6
    vv=w/(g@vh+c)                    # speed for which this slice is hit
    if not .01<vv<1: continue
    for ph in (np.arange(na)+.3)*2*pi/na:
        e=np.cos(ph)*a+np.sin(ph)*b; N=lambda s: ainv*np.eye(3)-cr.M(c*vh+sqrt(s)*e,w)
        for j in (0,1):
            s=n*n*w*w-c*c
            for _i in range(8):
                h=1e-3*s; lam,U=np.linalg.eigh(N(s)); u=U[:,j]; gr=u@((N(s+h)-N(s-h))/(2*h))@u; s=max(s-lam[j]/gr,s/4)
            k=c*vh+sqrt(s)*e+g; k2=k@k; f=4*pi*float(ghball(np.array([sqrt(k2)*.2]))[0])*(w*vh-k/vv)/(k2-w*w); D+=(u@f)**2/gr
    D*=2*pi/na/(8*pi*pi); up=(n*n-1)**2*w*w/vv**2*float(ghball(np.array([np.linalg.norm(g)*.2]))[0])**2/(g@g); rat.append(D/up)
print(f'{len(rat)} random slices, unreduced response at w=0.1: D_G/[(n^2-1)^2 w^2 gh^2/(v^2 G^2)] between {min(rat):.3f} and {max(rat):.3f} (Theorem F: <= 1+O(w^2))')
# range limits for a one-line atom, n(0)=1.5
A=4*pi/3+4*pi/1.25
for nm,x in (('5.45',5.45),('5.3536',5.3536),('4pi/3',4*pi/3),('-8pi/3',-8*pi/3)): print(f' 1/alpha={nm}: w/w0={sqrt(1-x/A):.4f}',end=';')
print(' n at 5.45:',round(sqrt(1+4*pi/(5.45-4*pi/3)),3),' n at 5.3536:',round(sqrt(1+4*pi/(5.3536-4*pi/3)),3))
for r0 in (.4,.2,.05):                # Table 1: the larger of E_+ and E_-
    for lam in (400,700): print(f'Table 1: r0={r0} {lam} nm:',' '.join('%.1e'%max(bound.E(2*pi*.3/lam,m,r0,.9,2.05/r0)[1:3]) for m in (1.33,1.5,2,2.42,3,3.3)))
from math import acos,degrees
w=2*pi*.3/400; e=bound.consts(w,1.5,.4)['eta']; x=1/(1.5*.9)**2; t=e/(.81*2.25*(2.25-e)); th=lambda y: degrees(acos(sqrt(y))); T=lambda m: 510998.95*(1/sqrt(1-1/m**2)-1); vl=w/(2*pi-sqrt(2.25+e)*w)
print(f'n=1.5, r0=.4, 400 nm: cone {th(x):.4f} +- {max(th(x-t)-th(x),th(x)-th(x+t)):.5f} degrees; threshold {T(1.5)/1e3:.2f} keV +- {T(sqrt(2.25-e))-T(1.5):.1f} eV; dark down to v={vl:.2e} = {510998.95*vl*vl/2:.3f} eV')
# visible light, any direction
for r0 in (.4,.2):
    s3,s2=S3(r0),Sslab(r0)
    for lam in (400,500,700):
        w=2*pi*.3/lam; print(f'lam={lam}: v=0.6, n=1.5, r0={r0}: leading form of Theorem F: average over directions {(1.25)**2*1.5*w**3/.36*s3:.2e}; regular G, every direction {1.25**2*w*w/.36*s2:.2e}')
# total loss against Cherenkov light, one-line atom, line at 100 nm, n(0)=1.5, a=.3 nm, r0=.3, v=.9, middle of the channel
w0=2*pi*.3/100; be=w0*w0/A; wp2=4*pi*be; w12=w0*w0-wp2/3; kb=2*exp(-gE+Cb(np.array((.5,.5)),.3)/(2*pi)); v=.9
br=log(kb*kb*v*v/wp2)-w12/wp2*(1-v*v); W=1.44/.3*wp2/(2*v*v)*br/.3e-7
wv=np.linspace(2*pi*.3/700,2*pi*.3/400,2001); n2=1+wp2/(w12-wv**2); ch=(wv*(1-1/(n2*v*v))).mean()*(wv[-1]-wv[0])*1.44/.3/.3e-7
print(f'total loss {W/1e3:.0f} keV/cm (bracket {br:.2f}); visible Cherenkov light {ch:.0f} eV/cm = {ch/W:.1e} of it; umklapp from w=2 pi v/(1+v): {197.327/.3*2*pi*v/(1+v)/1e3:.2f} keV')
print('MB',round(guard.mem()))

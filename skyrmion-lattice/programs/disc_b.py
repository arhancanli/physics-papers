"""Program B for the two radial discs: outward-rounded sums over 2^19 cells (own interval arrays).  usage: python3 disc_b.py RESULTDIR"""
import json,os,sys,numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); good=True
from interval import I
def trig(x):   # |sin y - sin m| <= |y-m|, the same for cos; 4e-15 covers the error of the library functions
    m=.5*(x.l+x.h); r=np.nextafter(np.maximum(x.h-m,m-x.l),np.inf)+4e-15; return I(np.sin(m)-r,np.sin(m)+r),I(np.cos(m)-r,np.cos(m)+r)
PI=I(3.141592653589793,3.1415926535897936)
for o in json.load(open(HERE+'/trials.json'))['disc']:
    a=[I(np.nextafter(x/1e7,-np.inf),np.nextafter(x/1e7,np.inf)) for x in o['a']]; K=len(a)
    n=2**19; L=np.arange(n)/n; t=I(L,L+1./n); mid=I(L+.5/n); rad=.5/n
    def horner(c,x):
        r=c[-1]+I(0.)
        for v in c[-2::-1]: r=r*x+v
        return r
    P=a; g=lambda x:PI-(1-x)*horner(P,x)
    d=[-PI+a[0]]+[(a[k]-a[k-1])*float(k+1) for k in range(1,K)]+[(-a[K-1])*float(K+1)]    # theta' = -pi + d/dt sum a_k (t^k - t^(k+1))
    d2=[d[k]*float(k) for k in range(1,K+1)]
    # enclose x=pi-theta and theta' on each cell by the mean value form
    dt=horner(d,mid)+horner(d2,t)*I(-rad,rad); gm=mid*g(mid); x=gm+(-dt)*I(-rad,rad)
    S,C=trig(x); w=1./n
    s2=S.sq(); j=I(np.maximum(L,1./n),L+1./n); q=s2*j.inv()                 # sin^2/t on cells k>=1
    g0=g(I(0.,1./n)); q0=I(0.,1./n)*g0.sq(); q=I(np.r_[0.,q.l[1:]],np.r_[q0.h,q.h[1:]])
    twopi=PI*2.
    A=((dt.sq()*t+q)*.5).sum()*w*twopi; B=-((dt*t-S*C).sum()*w*twopi); Z=((1+C)*t).sum()*w*twopi
    f=float(o['h']); h=I(np.nextafter(f,0),np.nextafter(f,9)); v=Z*h-(B.sq()*(A*4.).inv()); good=good and v.h<0
    print('h=%s A0 in [%.6f, %.6f] B0 in [%.6f, %.6f] C0 in [%.6f, %.6f] h*C0-B0^2/(4 A0) in [%.3e, %.3e]'%(o['h'],A.l,A.h,B.l,B.h,Z.l,Z.h,v.l,v.h),'negative' if v.h<0 else 'NOT DECIDED')
    if len(sys.argv)>1: json.dump(dict(h=o['h'],A=float(A.h),B=float(B.l),C=float(Z.h)),open(sys.argv[1]+'/disc_b_%s.json'%o['h'],'w'))
print('RESULT disc_b','OK' if good else 'FAIL')

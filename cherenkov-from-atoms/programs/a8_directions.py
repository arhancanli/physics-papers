# loss below threshold for directions that are not lattice directions: average over all directions against the bound of Theorem F, and the worst directions. Floating point.
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(80)
import numpy as np
from math import pi,sqrt
from crystal import ghball,lat
G=lat(26); G=G[(G**2).sum(1)>0]; g1=np.sqrt((G**2).sum(1))
def S3(r0): return (ghball(g1*r0)**2/g1**3).sum()+ (1/(2*pi**2))*np.log(1+0)*0
def Dlat(vh,w,v,n,r0):               # leading order: sum over G of ((n^2-1) w)^2 <|f_T|^2>/(16 pi^2), f_T transversal to K, averaged over the circle K.vh=c, |K|=n w
    c=w/v-G@vh; i=np.abs(c)<n*w
    if not i.any(): return 0.
    g=G[i]; c=c[i]; mu=c/(n*w); f=4*pi*ghball(g1[i]*r0)[:,None]*(w*vh-(g+c[:,None]*vh)/v)/(g1[i]**2)[:,None]
    fl=f@vh; f2=(f**2).sum(1); fp2=f2-fl**2
    return ((n*n-1)**2*w*w/(16*pi*pi)*(f2-(mu*mu*fl**2+(1-mu*mu)*fp2/2))).sum()
if __name__=='__main__':
    rng=np.random.default_rng(3); n=1.5
    for r0 in (.2,):
        s=S3(r0); print(f'S3(r0={r0}) = sum gh^2/|G|^3 = {s:.4f} (|G|<=2 pi 26)')
        for w in (.1,.03):
            for v in (.6,.2):
                N=6000 if w>.05 else 12000
                x=rng.normal(size=(N,3)); x/=np.linalg.norm(x,axis=1)[:,None]; d=np.array([Dlat(u,w,v,n,r0) for u in x]); b=(n*n-1)**2*n*w**3/v**2*s
                print(f' w={w} v={v}: mean over directions {d.mean():.2e} +- {d.std()/sqrt(N):.0e}; (2/3)(n^2-1)^2 n w^3 S3/v^2 = {2*b/3:.2e}; bound without 2/3 {b:.2e}; largest of {N}: {d.max():.1e}; share above 100*mean {np.mean(d>100*d.mean()):.1e}',flush=True)
    # worst case: tilt so that a whole row G=(2 pi,2 pi j,0) lies in the window
    for w in (.1,.03,.0038):
        v=.6; best=0
        for m in np.linspace(-.999,.999,81):
            th=np.arcsin((w/v+m*n*w)/(2*pi)); best=max(best,Dlat(np.array([np.sin(th),0,np.cos(th)]),w,v,n,.2),Dlat(np.array([np.sin(th)/sqrt(2)*1.,np.sin(th)/sqrt(2),np.cos(th)]),w,v,n,.2))
        print(f'worst tilt found, w={w} v={v}: {best:.2e} = {best/w**2:.3f} w^2')
    print('MB',round(guard.mem()))

import sys,time; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import ewald; ewald.guard(); ewald.limit(); from ewald import *
import crystal,bound
rng=np.random.default_rng(3); cr=crystal.Crystal(.2,20); mx=0
for i in range(12):
    w=rng.uniform(.05,.5); v=rng.uniform(.5,.95); b=rng.uniform(-.5,.5,2); Kp=rng.uniform(-3,3,2); c=0
    if b@b<.04: c=ballavg(b,w,v,.2)-s(w*.2)*Fline(-b,w,v)
    f=fvec(Kp[None].astype(complex),w,v,b,.2,c)[0]*np.exp(1j*Kp@b); g=cr.f(Kp,w,v,b,60); mx=max(mx,abs(f-g).max()/abs(f).max())
print('field f, 12 random cases, largest relative difference to crystal.py:',f'{mx:.1e}')
print('nodes test',[[round(float(D(1.5,.2,v,(.3,.1),.2,*N)),10) for v in (.6,.7,.999)] for N in ((8,24),(16,40),(16,64))])
B=((.5,.5),(.3,.1),(.05,.02)); t0=time.time()
for n in (1.33,1.5):
    for v in (.98/n,1.02/n,.9,.999):
        ft=max(0,1-1/(n*v)**2)
        for w in (.4,.2,.1,.05,.025):
            d=[float(D(n,w,v,b,.2)) for b in B]; e=[]
            for b in B:
                x=bound.E(w,n,.2,v,bound.ebfield(.2,sqrt(b[0]**2+b[1]**2))); e.append('-' if x is None else f'{x[1]:.1e}/{x[2]:.1e}')
            print(f'n={n} v={v:.4f} FT={ft:.6f} w={w}: (D-FT)/w^2 =',*(f'{(y-ft)/w**2:+.4f}' for y in d),' ratio',*(f'{y/ft:.6f}' if ft else f'{y:.0e}' for y in d),' bound up/lo',*e,flush=True)
print('s',round(time.time()-t0),'MB',rss())

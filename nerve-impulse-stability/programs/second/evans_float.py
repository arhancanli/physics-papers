# FLOATING POINT check, not a bound: Evans function (scalar product of the forward growing solution with the backward adjoint one), RK4, for both pulses; independent of the non-local operator. usage: evans_float.py FOLDER
import sys,numpy as np; sys.path.insert(0,sys.argv[1]); from hh_bvp import *
D=sys.argv[1]+'/data/'; PH=3**1.22
def prep(name,zl,zr,h,win=None):
    f=np.load(D+name+'.npz'); c=Col(f['x'],int(f['p'])); n=int(round((zr-zl)/h)); z=zl+h/2*np.arange(2*n+1); X=c.ev(f['X'],z); g,G,ga,F=coef(X[0],X[2:],PH,float(f['gna'])); r=rest(float(f['gna'])); cr=coef(r[0],r[2:],PH,float(f['gna']))
    if win: F=F.copy(); F[1]=np.where((z>win[0])&(z<win[1]),-F[1],F[1])
    V=X[0]; pk=np.sum((V[1:-1]>V[:-2])&(V[1:-1]>=V[2:])&(V[1:-1]>1.)); return dict(K=float(f['K']),h=h,n=n,z=z,co=(g,G,ga,F),r=cr,peak=V.max(),humps=int(pk),vmin=V.min(),gi=ga.min(1))
def evans(p,lam):
    K=p['K']; h=p['h']; g,G,ga,F=p['co']; g0,G0,y0,F0=p['r']; lam=np.asarray(lam,complex); m=len(lam)
    A=np.zeros((m,5,5),complex); A[:,0,1]=1; A[:,1,0]=K*(g0+lam); A[:,1,1]=K
    for i in range(3): A[:,1,2+i]=K*G0[i]; A[:,2+i,0]=F0[i]; A[:,2+i,2+i]=-y0[i]-lam
    e=np.linalg.eigvals(A); rho=e[np.arange(m),np.argmax(e.real,1)]
    def fw(k,y): u,q,w=y[0],y[1],y[2:]; return np.concatenate([[q-rho*u],[K*(q+(g[k]+lam)*u+G[:,k]@w)-rho*q],F[:,k][:,None]*u-(ga[:,k][:,None]+lam+rho)*w])
    def bw(k,y): u,q,w=y[0],y[1],y[2:]; return np.concatenate([[K*(g[k]+lam)*q+F[:,k]@w-rho*u],[u+K*q-rho*q],K*G[:,k][:,None]*q-(ga[:,k][:,None]+lam+rho)*w])
    one=np.ones(m,complex); y=np.array([one,rho]+[F0[i]/(rho+lam+y0[i]) for i in range(3)]); f=np.array([rho-K,one]+[K*G0[i]/(rho+lam+y0[i]) for i in range(3)])
    mid=2*int(np.argmin(np.abs(p['z'][::2])))
    for k in range(0,mid,2): a=fw(k,y); b=fw(k+1,y+h/2*a); c=fw(k+1,y+h/2*b); d=fw(k+2,y+h*c); y=y+h/6*(a+2*b+2*c+d)
    for k in range(2*p['n'],mid,-2): a=bw(k,f); b=bw(k-1,f+h/2*a); c=bw(k-1,f+h/2*b); d=bw(k-2,f+h*c); f=f+h/6*(a+2*b+2*c+d)
    return (y*f).sum(0)
def wind(p,s0,hi,top,ds):
    P=[complex(hi,0),complex(hi,top),complex(s0,top),complex(s0,0)]; L=[]
    for a,b in zip(P,P[1:]): L+=list(a+(b-a)*np.linspace(0,1,int(abs(b-a)/ds)+2)[:-1])
    v=evans(p,np.array(L+[P[3]])); inc=np.angle(v[1:]/v[:-1]); return inc.sum()/np.pi,np.abs(inc).max()
s=prep('slow',-13.5,45.,.005); q=prep('fast',-3.5,40.,.004)
for t,p in (('slow',s),('fast',q)): print(t,'peak V %.4f min V %.4f local maxima above 1 mV: %d; inf gam along pulse %s'%(p['peak'],p['vmin'],p['humps'],np.round(p['gi'],4)),flush=True)
for s0 in (-.25,.2,4.4,4.7): print('EVANS slow Re>=%.2f: zeros %.6f max step %.2f'%((s0,)+wind(s,s0,10.72,33.9,.08)),flush=True)
a,b=4.4,4.7; va,vb=evans(s,[a,b]).real
for _ in range(6): c=b-vb*(b-a)/(vb-va); a,va=b,vb; b=c; vb=evans(s,[c]).real[0]; 
print('beta %.6f'%b,'D(0)/D(.5) slow %.1e'%abs(np.divide(*evans(s,[0,.5]))),'fast %.1e'%abs(np.divide(*evans(q,[0,.5]))),flush=True)
print('EVANS fast Re>=-0.40: zeros %.6f max step %.2f'%wind(q,-.4,15.96,50.4,.1)); print('EVANS fast Re>=-0.44: zeros %.6f max step %.2f'%wind(q,-.44,15.96,50.6,.1),flush=True)
for w in ((-.5,.3),(.3,.9),(.9,1.5)): print('EVANS control m-coupling reversed',w,'zeros %.6f max step %.2f'%wind(prep('fast',-3.5,40.,.004,w),-.4,15.96,50.4,.1),'peak MB %.0f'%peak(),flush=True)

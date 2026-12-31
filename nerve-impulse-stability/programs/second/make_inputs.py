# How data/fast.npz, slow.npz, half.npz were made (floating point, about 3 minutes; not needed for the verification): cable simulation -> boundary value problem -> continuation in temperature through the fold
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from hh_bvp import *; import time; t0=time.time(); PH=3**1.22
def mesh(Zl,Zr,h=.03,a=1.2,b=3.0,gr=1.12,hmax=1.0):
    r=list(np.arange(0,round(b/h)+1)*h); s=h
    while r[-1]<Zr: s=min(s*gr,hmax); r.append(r[-1]+s)
    l=list(-np.arange(1,round(a/h)+1)*h); s=h
    while l[-1]>-Zl: s=min(s*gr,.25); l.append(l[-1]-s)
    return np.array(l[::-1]+r)
def show(tag,c,X,K,phi,gna,shifts,nev=10):
    S=[]; cov=[]
    for sg,lam,rad in c.eigen(X,K,phi,gna,shifts,nev):
        S+=list(lam); cov.append('%s:%.1f'%(np.round(sg,1),rad))
    S=np.array(S); S=S[S.imag>-1e-6]; S=S[np.argsort(-S.real)]; U=[]
    for l in S:
        if all(abs(l-u)>1e-5 for u in U): U.append(l)
    U=np.array(U); print(tag,'covered discs',' '.join(cov)); print('   eigenvalues Im>=0, Re>=-.75:',np.round(U[U.real>-.75][:16],6)); return U
# 1. fast pulse
c=Col(mesh(4.,45.)); t,rec,K=guess(); r0=rest(); X=np.empty((5,c.N)); d=np.gradient(rec[0],t)
for i,s in ((0,rec[0]),(1,d),(2,rec[1]),(3,rec[2]),(4,rec[3])): X[i]=np.interp(c.z,t,s,left=r0[i],right=r0[i])
X,K,phi,q,W,k=c.newton(X,K,PH); c2=Col(mesh(4.,45.,h=.02),8); X2,K2,*_=c2.newton(c.ev(X,c2.z),K,PH); print('FAST K %.12f'%K2); np.savez(D+'/data/fast.npz',x=c2.x,p=c2.p,X=X2,K=K2,phi=PH,gna=120.)
# 2. continuation
f=np.load(D+'/data/fast.npz'); cf=Col(f['x'],int(f['p'])); c=Col(mesh(14.,60.,h=.045,a=1.0,b=3.2,gr=1.1,hmax=1.),7); r0=rest()
def carry(c0,X0):
    X=c0.ev(X0,np.clip(c.z,c0.x[0],c0.x[-1])); o=(c.z<c0.x[0])|(c.z>c0.x[-1]); X[:,o]=r0[:,None]; return X
X,K,phi=carry(cf,f['X']),float(f['K']),PH
zz=np.linspace(-1,.5,30001); s0=zz[np.argmax(c.ev(X,zz)[0]>20.)]; X=c.ev(X,np.clip(c.z+s0,c.x[0],c.x[-1])); V0=20.
X,K,phi,q,W,k=c.newton(X,K,phi,V0=V0); print('fast on long mesh K %.9f'%K,'nodes',c.N); n=5*c.N
# wrong speed: K fixed 1 per cent higher: which temperature would be needed?
for fac in (1.01,.99):
    e=np.zeros(n+2); e[n]=1; Y0=np.concatenate([X.T.ravel(),[K,phi]]); s=c.newton(X,K,phi,V0=V0,tan=e,Y0=Y0,ds=(fac-1)*K); print('K*%.2f: BVP solvable only at temperature %.3f C (not 18.5)'%(fac,6.3+10*np.log(s[2])/np.log(3)))
ds=.25; old=None; log=[]; folds=0; Tm=lambda p:6.3+10*np.log(p)/np.log(3); saved={}
for st in range(400):
    t=q/np.sqrt(((W*q)**2).sum()); 
    if old is None: t*=np.sign(t[n+1])
    else: t*=np.sign((W*W*old)@t)
    Y0=np.concatenate([X.T.ravel(),[K,phi]])
    while True:
        Y=Y0+ds*t; s=c.newton(Y[:n].reshape(-1,5).T,Y[n],Y[n+1],V0=V0,tan=W*W*t,Y0=Y0,ds=ds,it=8,tol=1e-9)
        if s is not None: break
        ds/=2
        if ds<1e-4: sys.exit('continuation stuck at K %.4f T %.3f'%(K,Tm(phi)))
    X1,K1,p1,q,W,k=s; 
    if old is not None and (p1-phi)*(old[n+1])<0 and folds==0: folds=1; print('fold near T %.4f C K %.5f'%(Tm(phi),K))
    if folds and phi>3**2.37>=p1 and 30 not in saved: saved[30]=(X1,K1,p1)
    old=t; prev=phi; X,K,phi=X1,K1,p1
    if folds and V0==20. and X[0].max()<30:
        s0=zz[np.argmax(c.ev(X,zz)[0]>5.)] if c.ev(X,zz)[0].max()>5 else 0.; zz2=np.linspace(-6,.5,60001); s0=zz2[np.argmax(c.ev(X,zz2)[0]>5.)]; X=c.ev(X,np.clip(c.z+s0,c.x[0],c.x[-1])); V0=5.
        X,K,phi,q,W,k=c.newton(X,K,phi,V0=V0); old=-q/np.sqrt(((W*q)**2).sum()); print('  phase condition now V(0)=5')
    log.append((Tm(phi),K,X[0].max()))
    ds=min(ds*(1.3 if k<=3 else .8 if k>4 else 1.),.6); peak()
    if folds and phi<=PH: break
    if len(log)%8==0: print('  at T %.3f K %.4f maxV %.2f ds %.3f'%(Tm(phi),K,X[0].max(),ds),flush=True)
    if time.time()-t0>200: print('time: stopped at T %.3f K %.4f'%(Tm(phi),K)); break
L=np.array(log); print('branch (T,K,maxV):',' '.join('(%.2f,%.3f,%.1f)'%tuple(r) for r in L[::max(1,len(L)//14)])); print('steps',len(L),'time %.0f'%(time.time()-t0))
if 30 in saved: 
    X3,K3,p3=saved[30]; show('SLOW near 30 C (T %.3f K %.4f)'%(Tm(p3),K3),c,X3,K3,p3,120.,[.5,-.2,2j,3,7])
s=c.newton(X,K,PH if folds and phi<=PH*1.02 else phi,it=20,V0=V0)
if s: 
    X,K,phi=s[:3]; print('SLOW K=%.10f T %.3f speed %.5f m/s max V %.4f'%(K,Tm(phi),10*np.sqrt(K*.0238/(2*35.4*1e-3))/1e0/1e1*1000/1000*10,X[0].max()),flush=True); np.savez(D+'/data/slow.npz',x=c.x,p=c.p,X=X,K=K,phi=phi,gna=120.)
    show('SLOW',c,X,K,phi,120.,[.3,-.2,1,2j,4j,3,7,15],10)

g=guess(gna=60.,T=70.)
if g is None: print('half sodium conductance: no pulse in the simulation')
else:
    t,rec,Kg=g; r6=rest(60.); X=np.empty((5,c.N)); d=np.gradient(rec[0],t); print('half gNa: simulated K %.4f'%Kg)
    for i,sx in ((0,rec[0]),(1,d),(2,rec[1]),(3,rec[2]),(4,rec[3])): X[i]=np.interp(c.z,t,sx,left=r6[i],right=r6[i])
    s=c.newton(X,Kg,PH,60.,V0=50.,it=25)
    if s: print('HALF gNa: K=%.9f speed %.4f max V %.3f'%(s[1],10*np.sqrt(s[1]*.0238/(2*35.4*1e-3)),s[0][0].max())); np.savez(D+'/data/half.npz',x=c.x,p=c.p,X=s[0],K=s[1],phi=PH,gna=60.); show('HALF',c,s[0],s[1],PH,60.,[.3,-.2,2j,5])
print('peak MB %.0f time %.0f s'%(peak(),time.time()-t0))

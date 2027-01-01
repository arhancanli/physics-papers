# one zero-resistance island in a uniform film (sheet resistance 1): exact sum, closed forms; and islands with ANY filling
import numpy as np; from scipy.special import ellipj, ellipk; from common import *
import scipy.sparse as sp
def modulus(rho):                              # nome q = rho^2 -> k, k'
    q=rho*rho; n=np.arange(1,400); e=q**(n*n*1.0); t3=1+2*e.sum(); t4=1+2*((-1.0)**n*e).sum(); kp=(t4/t3)**2; return np.sqrt(1-kp*kp),kp
def V(t,w):
    n=np.arange(1,int(45/w)+9); return (-np.log(2*abs(np.sin(t/2)))-((1-np.tanh(n*w))*np.cos(n*t)/n).sum())/np.pi
def exact(a,b,c,w): d=2*np.pi-a-b-c; x=V(a+b,w)+V(b+c,w); return V(d,w)+V(b,w)-x, V(a,w)+V(c,w)-x
rng=np.random.default_rng(1); worst=0; viol=-9
for _ in range(300):
    rho=rng.uniform(.05,.8); k,kp=modulus(rho); K=ellipk(k*k); a=np.diff(np.append(np.sort(rng.uniform(0,2*np.pi,3)),2*np.pi),prepend=0); a=a if len(a)==4 else a[-4:]
    r=exact(a[0],a[1],a[2],-np.log(rho)); s=total(*r,1); p=1+k*k*np.prod([ellipj(K*t/np.pi,k*k)[0] for t in a]); worst=max(worst,abs(s-p)); viol=max(viol,np.log(1+kp)/np.pi-max(r))
ok=worst<1e-8 and viol<1e-12; print('300 islands, any contacts: |sum - (1 + k^2 sn sn sn sn)| <= %.1e; max reading below ln(1+k\')/pi: %s'%(worst,'never' if viol<1e-12 else 'YES'))
for rho in (.1,.3,.5,.6,.7,.8): kp=modulus(rho)[1]; r=exact(*[np.pi/2]*3,-np.log(rho)); print('round island radius %.2f area %2.0f%%: both readings %.3e r = %.2g of normal (closed form %.3e)'%(rho,100*rho*rho,r[0],r[0]/LN2PI,np.log(1+kp)/np.pi)); ok&=abs(r[0]-np.log(1+kp)/np.pi)<1e-12
for s in (.5,.8,.9,.95,.99): kp=((1-s*s)/(1+s*s))**2; print('thin cross, arms %.2f, area 0: both readings %.3e r = %.2g of normal'%(s,np.log(1+kp)/np.pi,np.log(1+kp)/np.pi/LN2PI))
from scipy.optimize import brentq
print('both readings of a round island below a fraction f of normal need rho >=',', '.join('%g: %.3f'%(f,brentq(lambda x:np.log1p(modulus(x)[1])/np.log(2)-f,.05,.9)) for f in (.1,.01,.001,1e-6)))
# any filling: ring in logarithmic polar coordinates, 12 cells of uniform film, then 24 rings of random cells
nt,nw,ni=96,12,24; h=2*np.pi/nt; rho=np.exp(-nw*h); k,kp=modulus(rho); g=np.arange(nt*(nw+ni+1)).reshape(nt,-1); up=np.roll(g,-1,0); f=lambda a:a.ravel(); K=ellipk(k*k)
def ring(S): return matrix([f(g[:,:-1]),f(up[:,:-1]),f(up[:,1:]),f(g[:,1:])],*[f(q) for q in S],g.size)
def fill(kind):
    o=np.ones((nt,nw+ni)); S=[o.copy(),o.copy(),0*o]; n=max(nt,ni)
    s=patches(rng,nt,rng.uniform(.5,4))[:,:ni]*np.exp(rng.uniform(-3,6)); a=patches(rng,nt,1.5)[:,:ni].clip(.05,20); t=np.pi*np.log(patches(rng,nt,1))[:,:ni]; c,d=np.cos(t),np.sin(t)
    if kind=='perfect': s,a=1e7,1.0
    l1,l2=s*a,s/a; S[0][:,nw:]=l1*c*c+l2*d*d; S[1][:,nw:]=l1*d*d+l2*c*c; S[2][:,nw:]=(l1-l2)*c*d; return S
hi=-9; low=9; N=0
for i in range(240):
    p=np.sort(rng.integers(0,nt,4)) if i%2 else np.array([0,24,48,72]); a=np.diff(np.append(p,p[0]+nt))
    while a.min()<6: p=np.sort(rng.integers(0,nt,4)); a=np.diff(np.append(p,p[0]+nt))
    R=readings(ring(fill('any')),list(g[p,0])); hi=max(hi,total(*R,1)-(1+k*k*np.prod([ellipj(K*2*t/nt,k*k)[0] for t in a]))); low=min(low,max(R)); N+=1
R=readings(ring(fill('perfect')),list(g[[0,24,48,72],0])); print('island of radius %.3f: perfect, on the grid %.5f (closed form %.5f); %d random fillings: largest excess of the sum over the perfect island %.1e, smallest larger reading %.5f'%(rho,R[0],np.log(1+kp)/np.pi,N,hi,low))
ok&=N==240 and hi<1e-3 and low>np.log(1+kp)/np.pi-1e-3; print('island.py','PASSED' if ok else 'FAILED')

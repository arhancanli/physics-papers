# R = E_c(0)/(T_c dC) in isotropic Eliashberg theory, energy as a chain of angles t_n, Newton steps; mu = repulsion with a smooth cut-off at 4 phonon energies.
import numpy as np, resource, sys
from scipy.optimize import brentq
from scipy.linalg import eigh
def pk():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576
    if m>280: sys.exit('memory %d'%m)
    return m
def setup(T,sp,M):
    n=np.arange(M); w=np.pi*T*(2*n+1); l=np.zeros(2*M+1)
    for L,O in sp: l+=L/(1+(2*np.pi*T*np.arange(2*M+1)/O)**2)
    c=np.concatenate([[0],np.cumsum(l)]); tail=c[M+n+1]-c[M-n]  # frequencies above the cutoff, exact for t_m=0
    return w+np.pi*T*tail,l[np.abs(n[:,None]-n[None])],l[n[:,None]+n[None]+1]
def grad(t,T,w,A,B,mu,f):
    s,c=np.sin(t),np.cos(t); S=(f*s).sum(); k=np.pi*T
    g=w*s+k*(s*(A@c)-c*(A@s)-s*(B@c)-c*(B@s))+2*k*mu*f*c*S
    d=w*c+k*(c*(A@c)+s*(A@s)-c*(B@c)+s*(B@s))-2*k*mu*f*s*S
    H=-k*(A*(np.outer(c,c)+np.outer(s,s))+B*(np.outer(c,c)-np.outer(s,s)))+2*k*mu*np.outer(f*c,f*c); H[np.diag_indices_from(H)]+=d
    return g,H
def F(t,T,w,A,B,mu,f): # F_n - F_s
    s=np.sin(t); v=2*np.sin(t/2)**2; k=np.pi*T; o=np.ones_like(t)  # cos(a-b)-1 = -(va+vb)+va vb+sa sb ; cos(a+b)-1 = -(va+vb)+va vb-sa sb
    ex=-2*(v*(A@o)).sum()+v@(A@v)+s@(A@s); ey=-2*(v*(B@o)).sum()+v@(B@v)-s@(B@s)
    return -2*(2*k*(w*v).sum()-k*k*(ex-ey)+2*k*k*mu*(f*s).sum()**2)
def fc(w,mu): return 1/(1+(w/4.)**6) if mu else np.zeros_like(w)
def low(T,sp,M,mu):
    w,A,B=setup(T,sp,M); g,H=grad(np.zeros(M),T,w,A,B,mu,fc(np.pi*T*(2*np.arange(M)+1),mu)); D=1/np.sqrt(w); e,v=eigh(D[:,None]*H*D,subset_by_index=[0,0]); return e[0],v[:,0]*D
def Msz(T,om): return int(min(900,max(24,om/(2*np.pi*T))))
def Tc(sp,mu,om=12.):
    hi=2.
    f=lambda lt: low(np.exp(lt),sp,Msz(np.exp(lt),om),mu)[0]
    # coarse then fixed M
    g=np.log(np.geomspace(.004,3,40)); v0=f(g[-1])
    for a in g[::-1][1:]:
        v=f(a)
        if v<0: break
        hi=a
    else: return None
    M=Msz(np.exp(a),om); return brentq(lambda x: low(np.exp(x),sp,M,mu)[0],a-.02,a+.22,xtol=1e-13),M
def dF(T,sp,mu,om,t0):
    M=Msz(T,om); w,A,B=setup(T,sp,M); f=fc(np.pi*T*(2*np.arange(M)+1),mu); t=t0(w)
    for it in range(200):
        g,H=grad(t,T,w,A,B,mu,f); E0=F(t,T,w,A,B,mu,f)
        try: np.linalg.cholesky(H); d=np.linalg.solve(H,g)
        except np.linalg.LinAlgError: d=g/(w+np.pi*T*(A.sum(1)-B.sum(1)+2*np.abs(B).sum(1)))
        s=1.
        while F(np.clip(t-s*d,-np.pi/2,np.pi/2),T,w,A,B,mu,f)<E0-1e-15 and s>1e-4: s/=2
        t=np.clip(t-s*d,-np.pi/2,np.pi/2)
        if np.abs(d).max()<1e-11: break
    return F(t,T,w,A,B,mu,f),(w,t)
def R(sp,mu=0.,om=12.,full=False):
    lt=Tc(sp,mu,om)
    if lt is None: return None
    lt,M0=lt
    T=np.exp(lt); x=(.02,.04); q=[]; M=M0
    # near Tc the number of frequencies is kept fixed: om scales with T
    for y in x:
        e,v=low(T,sp,M,mu); v=v*np.sign(v[0])/np.abs(v).max(); q.append(2*dF((1-y)*T,sp,mu,2*np.pi*(1-y)*T*(M+.5),lambda w:np.sqrt(y)*1.5*v[:len(w)])[0]/y**2)
    dC=2*q[0]-q[1]; D=1.9*T
    def one(z,om): return dF(z*T,sp,mu,om,lambda w:np.arctan2(D/(1+w**2),w))
    za=max(.04,12/(2*np.pi*T*800)); zb=1.4*za; e1,s1=one(za,om); e2,_=one(zb,om); E0=e1+(e1-e2)*za**2/(zb**2-za**2); L=sum(a for a,b in sp); gm=2*np.pi**2/3*(1+L); wl=np.exp(sum(a*np.log(b) for a,b in sp)/L)
    return dict(R=E0/dC,Tc=T,jump=dC/gm/T**2,e=E0/gm/T**2,x=T/wl,L=L)
if __name__=='__main__':
    p=lambda nm,r: print('%-34s Tc=%.4f jump/(gamma Tc)=%.3f Ec/(gamma Tc^2)=%.4f R=%.4f'%(nm,r['Tc'],r['jump'],r['e'],r['R']),flush=True)
    for L in (.4,.6,1.,1.5,2.,3.,6.,10.): p('one phonon lam=%g mu=0'%L,R([(L,1.)]))
    for L in (.6,1.,2.): p('one phonon lam=%g mu=.1'%L,R([(L,1.)],.1))
    p('two phonons, lead-like',R([(1.0,.51),(.55,1.)],.12)); print('peak %d MB'%pk())

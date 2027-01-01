# Second-order Coulomb drag of two isotropic two-band layers: nonlinear susceptibility Gamma(q,w) by quadrature on the energy shell
# (intraband electrons, intraband holes, interband), drag sums. Floating point. Units eV, nm.
# In this file the wave is cos(q.r + w t), so Gam has the sign of -n; only the product of two layers is used. Electrons E_e=sqrt(a^2+u^2)+al*a, holes E_h=sqrt(a^2+u^2)-al*a, a=c k^2; m_h/m_e=(1+al)/(1-al); transport time tau_b k^-p.
import numpy as np, sys, resource
NODES=int(__import__('os').environ.get('NODES','64')); C0=1.1545; kB=8.617e-5
xg,wg=np.polynomial.legendre.leggauss(NODES); xg=(xg+1)/2; wg=wg/2
class Layer:
    def __init__(s,u,al=0.,m=.033,te=1.,th=1.,p=0.,wrong=False): s.u,s.al,s.c,s.te,s.th,s.p,s.wrong=u,al,C0*.033/m,te,th,p,wrong
    def E(s,k,b): a=s.c*k*k; return np.sqrt(a*a+s.u**2)+b*s.al*a
    def v(s,k,b): a=s.c*k*k; return 2*s.c*k*(a/np.sqrt(a*a+s.u**2+1e-30)+b*s.al)
    def g(s,k,b): return (s.te if b>0 else s.th)*s.v(k,b)*(np.maximum(k,1e-9)/.2)**(-s.p)
    def kof(s,E,b):
        A=b*s.al; E=np.maximum(E,s.u); a=(-A*E+np.sqrt(np.maximum(A*A*E*E+(1-A*A)*(E*E-s.u**2),0)))/(1-A*A); return np.sqrt(np.maximum(a,0)/s.c)
    def ov(s,k,kp,q,sgn):
        a,b=s.c*k*k,s.c*kp*kp; e,f=np.sqrt(a*a+s.u**2+1e-30),np.sqrt(b*b+s.u**2+1e-30); cs=np.clip((k*k+kp*kp-q*q)/(2*k*kp+1e-30),-1,1); return .5*(1+sgn*(s.u**2+a*b*(2*cs*cs-1))/(e*f))
    def n(s,mu,T,N=4000):
        K=np.sqrt(40*T/s.c+(abs(mu)+s.u)/s.c); k=(np.arange(N)+.5)*K/N; return 4*(k*(f(s.E(k,1),mu,T)-f(s.E(k,-1),-mu,T))).sum()*K/N/(2*np.pi)
    def mu(s,n,T):
        lo,hi=-.5,.5
        for _ in range(45):
            m=(lo+hi)/2; lo,hi=(m,hi) if s.n(m,T)<n else (lo,m)
        return (lo+hi)/2
def f(e,mu,T): return 1/(np.exp(np.clip((e-mu)/T,-200,200))+1)
def tri(k,kp,q): return np.sqrt(np.maximum((k+kp+q)*(k+kp-q)*(k-kp+q)*(-k+kp+q),1e-300))/2     # k q |sin|
def cosq(k,kp,q): return (kp*kp-q*q-k*k)/(2*k*q+1e-30),(kp*kp+q*q-k*k)/(2*kp*q+1e-30)           # k.q, k'.q for k'=k+q
def bis(h,lo,hi):   # h(lo)<0<h(hi)
    for _ in range(50): m=(lo+hi)/2; t=h(m)>0; hi=np.where(t,m,hi); lo=np.where(t,lo,m)
    return hi
NB=4.; M=lambda x: (np.exp(NB*x*x)-1)/(np.exp(NB)-1); dM=lambda x: 2*NB*x*np.exp(NB*x*x)/(np.exp(NB)-1)   # node map: square-root end at x=0, dense near it
def intra(L,b,mu,T,q,w):   # >=0 piece: int d2k F (w(k')-w(k)).qhat [f(E)-f(E+w)] delta(E'-E-w)
    kpf=lambda k: L.kof(L.E(k,b)+w,b); K=np.sqrt((30*T+max(mu,0)+L.u+w.max())/L.c/(1-abs(L.al)))+q
    h=lambda k: np.minimum(q-(kpf(k)-k),k+kpf(k)-q); k0=bis(h,0*q,K); r=0.
    for x,y in zip(xg,wg):
        k=k0+(K-k0)*M(x); kp=kpf(k); c,cp=cosq(k,kp,q); e=L.E(k,b)
        r=r+y*dM(x)*(K-k0)*k*2*kp/(tri(k,kp,q)*L.v(kp,b)+1e-300)*L.ov(k,kp,q,1)*(L.g(kp,b)*cp-L.g(k,b)*c)*(f(e,mu,T)-f(e+w,mu,T))
    return r
def half(L,b,mu,T,q,w):   # interband, part where band b has the SMALLER momentum p; the other band has p2>=p. Returns int F (w_b(p)+w_-b(p2)).qhat [1-f_b-f_-b] with q along p2-p
    p2f=lambda p: L.kof(w-L.E(p,b),-b); ks=bis(lambda p: p-p2f(p),0*q,L.kof(w-L.u,b)); h=lambda p: np.minimum(q-(p2f(p)-p),p+p2f(p)-q)
    ok=(w>2*L.u)&(h(ks)>0); p0=bis(h,0*q,ks); r=0.
    for x,y in zip(xg,wg):
        p=p0+(ks-p0)*M(x); p2=p2f(p); c,cp=cosq(p,p2,q)
        r=r+y*dM(x)*(ks-p0)*p*2*p2/(tri(p,p2,q)*L.v(p2,-b)+1e-300)*L.ov(p,p2,q,-1)*(L.g(p,b)*c+L.g(p2,-b)*cp)*(1-f(L.E(p,b),b*mu,T)-f(L.E(p2,-b),-b*mu,T))
    return np.where(ok,r,0.)
def inter(L,mu,T,q,w): return half(L,-1,mu,T,q,w)-half(L,1,mu,T,q,w)   # hole at k smaller: q=k'-k along p2-p; electron at k' smaller: opposite
def Gam(L,n,T,q,w,parts=False):
    mu=L.mu(n,T); a,b,c=intra(L,1,mu,T,q,w),intra(L,-1,-mu,T,q,w),inter(L,mu,T,q,w); hs=-1 if L.wrong else 1
    return (-a,b,-c) if parts else -a+hs*b-c
def grid(T,nq=22,nw=18):
    km=np.sqrt(14*T/C0); q=np.linspace(.02,1.6,nq)*km; w=T*np.linspace(.03,2.9,nw)**2; return np.meshgrid(q,w,indexing='ij')
def Umat(L1,n1,L2,n2,T,q,d=4.,kap=4.):   # static Thomas-Fermi screening of both layers
    v=9.05/kap/q; P=[]
    for L,n in ((L1,n1),(L2,n2)): m=L.mu(n,T); P.append((L.n(m+.02*T,T)-L.n(m-.02*T,T))/(.04*T))
    e=np.exp(-q*d); return v*e/((1+v*P[0])*(1+v*P[1])-v*v*e*e*P[0]*P[1])
def kern(q,w,T): dw=np.gradient(w,axis=1); return q*dw/np.sinh(np.minimum(w/2/T,300))**2
def drag(L1,n1,L2,n2,T,G=None):   # +1 = electron-hole sign, normalised
    q,w=grid(T); g1,g2=(Gam(L1,n1,T,q,w),Gam(L2,n2,T,q,w)) if G is None else G; K=kern(q,w,T)*Umat(L1,n1,L2,n2,T,q)**2
    return -(K*g1*g2).sum()/np.sqrt((K*g1*g1).sum()*(K*g2*g2).sum())
def peak(): print("peak MB",round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)

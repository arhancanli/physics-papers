# Search for an exception to the chord statement with mixing of Landau levels. Local form, which implies it: dF/dln x <= beta(F), beta(F) = dG/dln w at G(w) = F, for every x; ratio r = beta(F)/F' must be >= 1.
import numpy as np, resource
from scipy.special import digamma, zeta
from scipy.optimize import minimize
g=lambda u: digamma(.5+1j*np.sqrt(u)).real-digamma(.5); dl=1e-3; dg=lambda u:(g(u*np.exp(dl))-g(u*np.exp(-dl)))/(2*dl)
s=np.linspace(-8,2.2,3001); z=np.exp(s); wz=2*np.exp(-z*z/2)/np.sqrt(2*np.pi)*z*(s[1]-s[0])
La=np.linspace(-14,30,2201); GT=np.array([(wz*g(np.exp(a)*z*z)).sum() for a in La]); DT=np.array([(wz*dg(np.exp(a)*z*z)).sum() for a in La])
beta=lambda F:np.interp(F,GT,DT); Gt=lambda w:np.interp(np.log(w),La,GT)
def basis(K,N):        # real-space grid of K points: resolves g(x X^2), whose width is .5/sqrt(x); Hermite functions by recursion
    X=np.linspace(-1,1,K)*(np.sqrt(2*N)+5); psi=[np.pi**-.25*np.exp(-X*X/2)]; psi.append(np.sqrt(2)*X*psi[0])
    for n in range(2,N): psi.append(np.sqrt(2/n)*X*psi[-1]-np.sqrt((n-1)/n)*psi[-2])
    return X*X,np.array(psi)*np.sqrt(X[1]-X[0])
B40,B90=basis(1400,40),basis(5000,90)
def squeeze(nu,v,x):     # best Gaussian state: v -> v A, A A^T = M
    def f(q,out=False):
        c,s_=np.cos(q[1]),np.sin(q[1]); A=np.array([[c,-s_],[s_,c]])@np.diag([np.exp(q[0]),np.exp(-q[0])]); y=v@A
        return y if out else float(nu@Gt(.5*x*(y*y).sum(1)+1e-30))
    c=[(a,b) for a in np.linspace(0,2.5,8) for b in np.linspace(0,np.pi,10)[:-1]]; q=min(c,key=f); return f(minimize(f,q,method='Nelder-Mead',options=dict(maxfev=60)).x,True)
def loc(nu,v,x,Q=None,W=None,B=None):   # nu weights, Q rows of gap functions (orthonormal in nu)
    ev,U=B or B40; N=U.shape[0]; q=1 if Q is None else len(Q); Q=np.ones((1,len(nu))) if Q is None else Q
    M=np.zeros((q*N,q*N),complex); Dm=np.zeros_like(M)
    for m in range(len(nu)):
        r=np.hypot(*v[m]); ph=np.exp(1j*np.arctan2(v[m,1],v[m,0])*np.arange(N))[:,None]*U; u=x*r*r*ev+1e-300; P=nu[m]*np.outer(Q[:,m],Q[:,m])
        M+=np.kron(P,(ph*g(u))@ph.conj().T); Dm+=np.kron(P,(ph*dg(u))@ph.conj().T)
    if W is not None: M+=np.kron(W,np.eye(N))
    e,V=np.linalg.eigh(M); c=V[:,0]; F=e[0]; return beta(F)/float((c.conj()@Dm@c).real),F,float((abs(c.reshape(q,N)[:,-6:])**2).sum()),float((abs(c.reshape(q,N)[:,0])**2).sum())
def unpack(par,m,two):
    nu=np.exp(par[:m]-par[:m].max());nu/=nu.sum(); v=np.exp(par[m:2*m])[:,None]*np.c_[np.cos(par[2*m:3*m]),np.sin(par[2*m:3*m])]; x=np.exp(par[3*m]); Q=W=None; n0=nu
    if two:
        A=par[3*m+1:5*m+1].reshape(2,m)*np.sqrt(nu); Q=np.linalg.qr(A.T)[0].T/np.sqrt(nu); W=np.diag([0,np.exp(np.clip(par[5*m+1],-6,5))]); n0=nu*Q[0]**2
    return n0,nu,v,x,Q,W
def obj(par,m,two,full=False):
    try:
        n0,nu,v,x,Q,W=unpack(par,m,two); y=squeeze(n0,v,x); r,F,tail,low=loc(nu,y,x,Q,W)
        if full: r2=loc(nu,y,x,Q,W,B90); return r,r2,low
        return r+50*max(tail-1e-5,0)+(1 if not .2<F<3. else 0)     # T between .05 and .82 T_c
    except Exception: return 9.
rng=np.random.default_rng(5)
for m,two in((2,0),(3,0),(4,0),(3,1)):
    n=3*m+1+(2*m+1 if two else 0); L=[]
    for q in range(250): par=rng.normal(0,1.,n); par[3*m]=rng.uniform(-3,4.5); L.append((obj(par,m,two),tuple(par)))
    L.sort(); res=sorted((lambda q:(q.fun,tuple(q.x)))(minimize(obj,L[k][1],args=(m,two),method='Nelder-Mead',options=dict(maxfev=350,xatol=1e-4,fatol=1e-8))) for k in range(3))
    a=obj(np.array(res[0][1]),m,two,True); print('%d directions, %d gap function(s): 250 random models, smallest r %.4f; three searches down, then 40 and 90 levels: %.5f %.5f at T = %.2f T_c'%(m,1+two,L[0][0],a[0],a[1][0],np.exp(-a[1][1])))
print('peak %d MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

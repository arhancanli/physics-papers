# SECOND PROGRAM for the integral J(k) of Section 9.5: radial functions from power series with 120 digits, own quadrature; and the large-k formula (9.7).
import mpmath as mp, numpy as np, resource
from scipy.integrate import solve_ivp
from scipy.special import gamma as Ga
mp.mp.dps=120
def series(k,nu,rs):
    g=mp.sqrt(1-nu*nu); a=[mp.mpf(1)]; b=[-nu/(1+g)]; n=1
    # G=r^g sum a_n r^n: (g+n-1)a_n - nu b_n = (k+1) b_{n-1}; (g+n+1) b_n + nu a_n = -(k-1) a_{n-1}
    while n<900:
        A=g+n-1;B=g+n+1;R1=(k+1)*b[-1];R2=-(k-1)*a[-1];d=A*B+nu*nu
        a.append((R1*B+nu*R2)/d); b.append((A*R2-nu*R1)/d); n+=1
    return [(r**g*mp.polyval(a[::-1],r),r**g*mp.polyval(b[::-1],r)) for r in rs]
def J_series(k,nu):
    nu=mp.mpf(nu);g=mp.sqrt(1-nu*nu);tau=(1-g)/nu;k=mp.mpf(k)
    x,w=np.polynomial.legendre.leggauss(300); lo,hi=mp.log(mp.mpf(10)**-9),mp.log(12/nu)
    x=[mp.mpf(float(t)) for t in x]; t=[(hi-lo)/2*y+(hi+lo)/2 for y in x]; rs=[mp.exp(y) for y in t]
    P=series(k,nu,rs);Q=series(2*g-k,nu,rs); s=mp.mpf(0)
    for i,r in enumerate(rs): s+=mp.mpf(float(w[i]))*(hi-lo)/2*r**(2*g-1)*mp.exp(-2*nu*r)*(tau*P[i][0]+P[i][1])*(tau*Q[i][0]+Q[i][1])
    return s
def J_ode(k,nu):   # differential equation, regular solution ~ r^g(1,-tau)
    g=np.sqrt(1-nu*nu);tau=(1-g)/nu; T=np.linspace(np.log(1e-9),np.log(12/nu),400001 if abs(k)>50 else 40001); r=np.exp(T)
    X=[]
    for q in (k,2*g-k):
        f=lambda t,y:(lambda r:[y[0]+(r*(q+1)+nu)*y[1],-y[1]-(r*(q-1)+nu)*y[0]])(np.exp(t))
        s=solve_ivp(f,(T[0],T[-1]),[r[0]**g,-tau*r[0]**g],method='DOP853',t_eval=T,rtol=1e-11,atol=1e-16,max_step=0.5); X.append(tau*s.y[0]+s.y[1])
    y=r**(2*g-1)*np.exp(-2*nu*r)*X[0]*X[1]; h=T[1]-T[0]
    return h/3*(y[0]+y[-1]+4*y[1:-1:2].sum()+2*y[2:-2:2].sum())
def Csig(s,nu):
    g=np.sqrt(1-nu*nu);tau=(1-g)/nu
    f=lambda t,y:[y[0]+(np.exp(t)*s+nu)*y[1],-y[1]-(np.exp(t)*s+nu)*y[0]]
    out=[]
    for R in (400.,401.5):
        S=solve_ivp(f,(np.log(1e-9),np.log(R)),[1e-9**g,-tau*1e-9**g],method='DOP853',rtol=1e-11,atol=1e-16)
        z=S.y[1,-1]+1j*S.y[0,-1]; th=s*R+nu*np.log(R)
        # first-order correction: c = C - conj(C) e^{-2i th} * (-1/t)/(-2i s) + O(1/t^2)
        c=z*np.exp(-1j*th); C=c-(-1/R)*np.exp(-2j*th)*np.conj(c)/(-2j*s); out.append(C)
    return np.mean(out)
for nu in (0.3,0.6,0.85):
    g=np.sqrt(1-nu*nu);tau=(1-g)/nu
    for dk in (0.2,1.5): 
        k=1+2*g+dk; print('nu=%.2f k=%.3f J series=%s ODE=%.9e'%(nu,k,mp.nstr(J_series(k,nu),10),J_ode(k,nu)))
    z=2*g-1+2j*nu; Q=(1-1j*tau)**2*Csig(1,nu)*Csig(-1,nu)*Ga(z)*(2*nu-2j*g)**(-z)
    for k in (30.,100.,300.,1000.):
        print('   k=%6.0f (k(k-2g))^g*J=%.6f  formula (9.7)=%.6f  |Q|/2=%.5f'%(k,(k*(k-2*g))**g*J_ode(k,nu),0.5*(Q*np.exp(1j*nu*np.log(k*(k-2*g)))).real,abs(Q)/2))
print('RESULT ok maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)

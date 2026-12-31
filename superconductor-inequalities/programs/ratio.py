# R = E_c(0)/(T_c dC): random pairing matrices without negative eigenvalue, pair breaking, structure in the density of states.
import numpy as np, resource
from scipy.special import digamma, zeta
from scipy.optimize import minimize, minimize_scalar, brentq
R0=7*zeta(3)/(16*np.exp(2*np.euler_gamma)); rng=np.random.default_rng(7)
def R(f2,m,W):               # f2: gap function with <f^2>=1; W: extra cost matrix orthogonal to f (in the basis sqrt(m) x), D0 = 1
    s=np.sqrt(m); fun=lambda x:(s*x)@W@(s*x)+np.sum(m*(x*x*np.log(abs(x)+1e-300)-x*x/2)); b=min((minimize(fun,f2*a,tol=1e-13).fun for a in (.4,.7,1.)))
    return -2*b*R0*np.sum(m*f2**4)
lo=9; up=0
for q in range(400):
    n=5; m=rng.dirichlet(np.ones(n)); f=rng.normal(size=n)*np.exp(rng.normal(size=n)*.5*(q%3)); f/=np.sqrt(m@f**2); P=np.eye(n)-np.outer(np.sqrt(m)*f,np.sqrt(m)*f); A=rng.normal(size=(n,n)); W=P@(A@A.T)@P*np.exp(rng.normal()); x=R(f,m,W); s=R0*(m@f**4)*np.exp(-m@(f*f*np.log(f*f))); lo=min(lo,x/R0); up=max(up,s/x)
print('400 random models: smallest R/R0 %.5f; trial-state bound/R at most %.7f'%(lo,up)); one=R(np.ones(3),np.ones(3)/3,np.zeros((3,3))); print('one gap: R = %.6f, R0 = %.6f'%(one,R0)); print('CONTROL floor raised by 1 per cent: %s'%('refused' if one<1.01*R0 else 'ACCEPTED'))
ph=(np.arange(40)+.5)*np.pi/80
def terms(D,w,G,d):          # integrand per frequency after subtraction of D^2/(w+G); minimised over the angles
    if d:
        x=D*np.cos(2*ph)[None,:]; lo=np.zeros_like(w); hi=np.ones_like(w)
        for _ in range(48): c=(lo+hi)/2; o=(w+G*c)[:,None]; r=(o/np.sqrt(o*o+x*x)).mean(1); lo=np.where(r>c,c,lo); hi=np.where(r>c,hi,c)
        o=(w+G*c)[:,None]; e=np.sqrt(o*o+x*x); return .5*D*D/(w+G)+2*w*(1-(o/e).mean(1))-2*(x*x/e).mean(1)+G*(1-(o/e).mean(1)**2)
    lo=np.zeros_like(w); hi=np.full_like(w,np.pi/2)
    for _ in range(48): t=(lo+hi)/2; r=w*np.sin(t)-D*np.cos(t)+G*np.sin(t)*np.cos(t)>0; hi=np.where(r,t,hi); lo=np.where(r,lo,t)
    return D*D/(w+G)+4*w*np.sin(t/2)**2-2*D*np.sin(t)+G*np.sin(t)**2
u,q=np.polynomial.legendre.leggauss(260)
def E(T,G,d,c2):             # condensation energy at temperature T, T_c = 1
    if T==0: lw=u*14-3; w=np.exp(lw); wt=q*14*w; A=np.log(G/(2*np.pi))-digamma(.5+G/(2*np.pi))
    else: w=np.pi*T*(2*np.arange(700)+1); wt=2*np.pi*T*np.ones(700); A=np.log(T)+digamma(.5+G/(2*np.pi*T))-digamma(.5+G/(2*np.pi))
    r=minimize_scalar(lambda D:c2*D*D*A+wt@terms(D,w,G,d),bounds=(1e-4,8+3*G),method='bounded',options=dict(xatol=1e-7)); return -r.fun
for d,nm in ((0,'one gap, magnetic scattering'),(1,'d wave, ordinary scattering')):
    o=[]
    for G in (.02,.3,1.,3.,6.,12.,25.):
        a=[2*E(1-y,G,d,.5 if d else 1.)/y**2 for y in (.03,.06)]; tc=np.exp(-(digamma(.5+G/(2*np.pi))-digamma(.5))); o.append('%.3f:%.3f'%(tc,E(0,G,d,.5 if d else 1.)/(2*a[0]-a[1])))
    print(nm+', T_c/T_c0 : R  '+' '.join(o))
def dos(N):                  # constant pairing matrix element, density of states N(E), even; T_c = 1
    x=np.linspace(-16,16,40001); e=np.exp(x); w=e*(x[1]-x[0]); n=N(e); th=np.tanh(e/2)
    D=brentq(lambda D:np.sum(w*n*(1/np.sqrt(e*e+D*D)-th/e)),.05,20); r=np.sqrt(e*e+D*D); Ec=np.sum(w*n*(2*D*D/(r+e)-D*D/r))
    b=-.25*np.sum(w*n/e*np.where(e<1e-3,-e/12,(.5/np.cosh(np.minimum(e,600)/2)**2-th/e)/e)); a=np.sum(w*n*.5/np.cosh(np.minimum(e,600)/2)**2); return Ec/(a*a/(2*b))
print('constant density of states %.5f; Dirac |E| %.4f; |E|^.5 %.4f'%(dos(lambda e:1+0*e),dos(lambda e:e),dos(lambda e:e**.5)))
print('dip to one half of half-width W/T_c : R  '+' '.join('%g:%.4f'%(W,dos(lambda e:1-.5/(1+(e/W)**2))) for W in (.3,1,3,5,10,30))+'   peak (+1): '+' '.join('%g:%.4f'%(W,dos(lambda e:1+1/(1+(e/W)**2))) for W in (.3,1,3,10)))
print('peak %d MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

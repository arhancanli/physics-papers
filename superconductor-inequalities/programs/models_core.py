# The pair operator with many Landau levels.
import numpy as np
from scipy.special import digamma
from curve import g, Ga
NL=30; X=np.linspace(-15,15,3001); dx=X[1]-X[0]
P=[np.pi**-.25*np.exp(-X*X/2)]; P.append(np.sqrt(2)*X*P[0])
for n in range(1,NL-1): P.append(np.sqrt(2/(n+1))*X*P[n]-np.sqrt(n/(n+1))*P[n-1])
P=np.array(P); N0=np.arange(NL)
lw=np.linspace(-13,18,1500); LG=np.array([Ga(np.exp(x)) for x in lw]); Gi=lambda y:np.exp(np.interp(np.log(y),np.log(LG),lw)); gu=np.exp(np.linspace(-14,30,20000)); gi=lambda y:np.exp(np.interp(np.log(y),np.log(g(gu)),np.log(gu)))
def F(x,vs,mu,U,d,zee=0.):       # lowest eigenvalue; x = field/T^2 in reduced units; W = diag(d); zee*x = spin term
    A=np.zeros((len(d)*NL,)*2,complex)
    for j,(a,b) in enumerate(vs):
        s=np.sqrt(x*(a*a+b*b))*X
        f=g(s*s) if zee==0 else .5*(digamma(.5+1j*(s+zee*x)).real+digamma(.5+1j*(s-zee*x)).real)-digamma(.5)
        A+=mu[j]*np.kron(np.outer(U[:,j].conj(),U[:,j]),((P*f)@P.T*dx)*np.exp(1j*np.arctan2(b,a)*(N0[:,None]-N0[None])))
    return np.linalg.eigvalsh(A+np.kron(np.diag(d),np.eye(NL)))[0]

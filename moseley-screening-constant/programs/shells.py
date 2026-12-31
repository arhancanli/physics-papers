# third computation of s in floating point (radial quadrature, l sums): Bohr shells, direct minus exchange, 1s minus 2p, unit charge
import numpy as np, sys
from scipy.special import gammaln
P,K=24,150; R=90.0
x,w=np.polynomial.legendre.leggauss(P)
V=np.polynomial.legendre.legvander(x,P-1); Vi=np.linalg.inv(V)
C=np.zeros((P,P))
for j in range(P):
    c=np.zeros(j+1); c[j]=1; ci=np.polynomial.legendre.legint(c,lbnd=-1); C[:,j]=np.polynomial.legendre.legval(x,ci)
C=C@Vi
ed=R*(np.linspace(0,1,K+1))**2
h=np.diff(ed)/2; r=(ed[:-1,None]+h[:,None]*(x+1)); W=h[:,None]*w
def lag(k,a,z):
    p0=np.ones_like(z)
    if k==0: return p0
    p1=1+a-z
    for i in range(1,k): p0,p1=p1,((2*i+1+a-z)*p1-(i+a)*p0)/(i+1)
    return p1
def Rnl(n,l):
    z=2*r/n
    return np.exp(0.5*(gammaln(n-l)-gammaln(n+l+1))-r/n+l*np.log(z))*lag(n-l-1,2*l+1,z)*2/n**2
def G(k,f):
    tot=0.; acc=0.
    for i in range(K):
        a=ed[i]; b=ed[i+1]; ri=r[i]
        e=(ri/b)**k
        loc=C@(f[i]*e)*h[i]
        inn=(acc*(a/b)**k if i else 0)+loc
        tot+=2*np.sum(W[i]*f[i]/ri*inn/e)
        acc=(acc*(a/b)**k if i else 0)+np.sum(W[i]*f[i]*e)
    return tot
R1=Rnl(1,0);R2=Rnl(2,1)
print("norm",np.sum(W*r*r*R1**2),np.sum(W*r*r*R2**2))
def pot(f):
    a=np.concatenate([[0],np.cumsum(np.sum(W*f,1))])[:-1]; q=a[:,None]+(C@f.T).T*h[:,None]
    g=f/r; tb=np.sum(W*g); b=np.concatenate([[0],np.cumsum(np.sum(W*g,1))])[:-1]; p=tb-(b[:,None]+(C@g.T).T*h[:,None])
    return q/r+p
dV=pot(r*r*R1**2)-pot(r*r*R2**2)
def shell(n):
    D=X=0.
    for l in range(n):
        Rn=Rnl(n,l); D+=2*(2*l+1)*np.sum(W*r*r*Rn**2*dV)
        x1=G(l,r*r*R1*Rn)
        x2=(l+1)/(2*l+3)*G(l+1,r*r*R2*Rn)
        if l: x2+=l/(2*l-1)*G(l-1,r*r*R2*Rn)
        X+=x1-x2
    return D,X
print("J1s1s (5/8)",np.sum(W*r*r*R1**2*pot(r*r*R1**2)),"K1s1s",G(0,r*r*R1*R1),"J1s2p 59/243=",59/243,np.sum(W*r*r*R1**2*pot(r*r*R2**2)))
N=36; d=np.array([shell(n) for n in range(1,N+1)])
f=4/3
for n in (1,2,3,4,5,6,8,10,20,36): print(n,"partial s",f*(d[:n,0].sum()-d[:n,1].sum()),"n^3*term",n**3*f*(d[n-1,0]-d[n-1,1]))
from scipy.special import zeta
ns=np.arange(1,N+1)
for lo in (12,16,20):
    for m in (5,6):
        S=[]
        for c in (0,1):
            y=d[lo-1:,c]*ns[lo-1:]**3.; A=np.vander(1/ns[lo-1:]**2.,m,increasing=True); co=np.linalg.lstsq(A,y,rcond=None)[0]
            S.append(f*(d[:,c].sum()+sum(co[j]*zeta(3+2*j,N+1) for j in range(m))))
        print("tail fit from",lo,"terms",m,"direct",S[0],"exch",S[1],"s",S[0]-S[1])

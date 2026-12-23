# temperature_3.py: lower bounds of c(T), equation (2.9) of the paper; a third program, written separately from the other two.
# Method: the integrand is a decreasing function of E, so a sum over bins of E with rigorous bounds N-<=N<=N+ of the distribution function
# N(l)=|{q: E(q)<=l}|/(2 pi)^3 is an upper bound. Double precision with outward allowances (1e-10 for N, 1e-9 for sums).
import numpy as np
from scipy.optimize import brentq
M=6000; dl=4/M; i=np.arange(M+1); a=np.arccos(np.clip(1-i*dl/2,-1,1))/np.pi; p=np.diff(a); cum=np.concatenate([[0.],np.cumsum(np.convolve(np.convolve(p,p),p))]); ball=1/(6*np.pi**2)
def Nup(l):      # cells of the sum of three one-dimensional distributions; for l<2 also |q|^2-|q|^4/12<=E
    n=np.clip(np.floor(l/dl+1e-9).astype(int)+1,0,len(cum)-1); r2=np.where(l<2,6*(1-np.sqrt(np.maximum(1-np.minimum(l,2)/3,0))),1e9); return np.where(l>=12,1.,np.minimum(np.minimum(cum[n]+2e-10,1.),ball*r2**1.5*(1+1e-10)))
def Nlo(l):      # E<=|q|^2 gives the second bound for l<pi^2
    n=np.clip(np.floor(l/dl-1e-9).astype(int)-2,0,len(cum)-1); return np.where(l>=12,1.,np.maximum(np.maximum(cum[n]-2e-10,0),np.where(l<=9.8,ball*np.minimum(l,9.8)**1.5*(1-1e-10),0)))
l=np.unique(np.concatenate([np.geomspace(2e-6,12,6000),np.linspace(.01,12,6000)])); NU,NL=Nup(l),Nlo(l)
def upper(c): k=np.concatenate([[-c[0]],c[:-1]-c[1:],[c[-1]]]); return np.where(k>=0,k*NU,k*NL).sum()+1e-9*(1+np.abs(k*NU).sum())
eta=lambda x:-(1+x)/2*np.log((1+x)/2)-(1-x)/2*np.log((1-x)/2)
def eps_min(T):   # lower end of eps: 3x+T eta(x)>=max_M[3M^2/2+T eta(M)]; any M gives a valid (smaller) right side
    m=np.linspace(0,1,20001)[:-1]; g=max(1.5,(1.5*m*m+T*eta(m)).max()); return brentq(lambda x:3*x+T*eta(x)-g,0,.9999)-1e-9
def F(E,D,T): x=np.sqrt(np.maximum(D*E/2,1e-300))/T; return T/E*np.where(x<1e-6,1+1e-12,x/np.tanh(np.maximum(x,1e-6)))   # F(1/E,2D), increasing in 1/E and in D
def loss(T,b,x,y):    # upper bound of int (1-bE)^+ F for all eps in [x,y]; D=3(eps+min(eps,4/3-2eps)C) with C=1-E/6
    A=l[:-1]; C=1-A/6; D=np.maximum(np.max([3*(e+min(e,4/3-2*e)*C) for e in {x,y,min(max(x,4/9),y)}],axis=0),0)     # C>=0: D is concave in eps with its kink at 4/9; C<0: D increases in eps. So the maximum on [x,y] is at x, y or 4/9
    D=D*(1+1e-13); c=np.maximum(1-b*A,0)*F(A,D,T)
    head=1.001*ball*(3*T*np.sqrt(l[0])+np.sqrt(3.)*1.5*l[0]); return upper(c*(1+1e-12))+head
def constant(T,cells=320):
    lo,hi=eps_min(T),np.sqrt(12)/6+1e-12; g=np.linspace(lo,hi,cells+1); worst=9
    for x,y in zip(g[:-1],g[1:]):
        best=-9
        for b in (0.,.03,.06,.075,1/12,.087,.09,.095,.1,.105,.11,.115,.12,.125,.13): best=max(best,.5-3*b*(1-x)-loss(T,b,x,y))
        worst=min(worst,best)
    return worst-1e-9,lo
if __name__=='__main__':
    for T in (.1,.2,.3,.5,.7,1.,1.2,1.3,1.4,1.45,1.5,1.55,1.6,1.61): c,lo=constant(T); print('T=%.2f : c(T) >= %.5f   (eps from %.4f)'%(T,c,lo),flush=True)
    print('RESULT temperature_3 done')

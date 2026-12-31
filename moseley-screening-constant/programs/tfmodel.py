# model of Section 6: orbitals of the Thomas-Fermi potential of a neutral atom; first-order 1s-2p shift with hydrogen functions
# Numerov on a logarithmic grid, node counting and bisection for all levels at once, two-sided vectors
import sys,resource,numpy as np
from scipy.integrate import solve_ivp
LAM=0.772001872658765;FF=13.270973848;S=1.59672561931129146;B0=7.18744600214;C=1.5880710226/(0.5*(0.75*np.pi)**(2/3))
f=lambda t,y:[y[1],y[1]+np.exp(1.5*t)*max(y[0],0)**1.5]
t0,t1=np.log(1e6),np.log(1e-9);u=FF*1e6**-LAM
_s=solve_ivp(f,(t0,t1),[144e-18*(1-u),-432e-18*(1-u*(1+LAM/3))],rtol=1e-11,atol=1e-30,method='DOP853',dense_output=True)
K=_s.y[0,-1]**(-1/3); PH=lambda x:K**3*_s.sol(np.log(np.clip(K*x,1e-9,1e6)))[0]
print("TF check slope %.7f (exact 1.5880710)"%((PH(np.array([1e-6]))[0]-1)/1e-6*-1+4/3*1e-3+1.588e-3))
b0=0.5*(0.75*np.pi)**(2/3)
def run(Z,M,rmin=1e-3,rmax=60.,scr=1.0):
    b=b0*Z**(-1/3); t=np.linspace(np.log(rmin/Z),np.log(rmax),M);h=t[1]-t[0];r=np.exp(t)
    W=2*r*r*(-Z*PH(r/b)/r)
    def coef(i,E,l): g=(l+.5)**2+W[i]-2*r[i]**2*E; x=np.minimum(h*h*g/12,0.5); return 2+12*x/(1-x)
    def count(E,l):
        q=coef(0,E,l)-np.exp(-(l+.5)*h); c=(q<0).astype(int)
        for i in range(1,M):
            q=coef(i,E,l)-1/q; c+=q<0
        return c
    ls=np.arange(0,120.); n0=count(np.full(len(ls),-1e-7),ls); ls=ls[n0>0]; n0=n0[n0>0]
    l=np.concatenate([np.full(n,a) for a,n in zip(ls,n0)]); k=np.concatenate([np.arange(n) for n in n0])
    lo=-0.55*Z*Z/(l+k+1)**2; hi=np.full(len(l),-1e-7)
    for _ in range(60):
        m=-np.sqrt(lo*hi); c=count(m,l); up=c<=k; lo=np.where(up,m,lo); hi=np.where(up,hi,m)
        if np.max(hi/lo-1)>-1e-12 and _>45: break
    E=-np.sqrt(lo*hi); o=np.argsort(E); E,l,k=E[o],l[o],k[o]
    g=2*(2*l+1); cum=np.cumsum(g); n=int(np.searchsorted(cum,Z))+1; n=min(n,len(E)); E,l,k,g=E[:n],l[:n],k[:n],g[:n]
    q=np.minimum(1,(Z-(cum[:n]-g))/g); miss=Z-np.sum(q*g)
    F=np.empty((M,n));Bk=np.empty((M,n));co=np.array([coef(i,E,l) for i in range(M)])
    F[0]=co[0]-np.exp(-(l+.5)*h)
    for i in range(1,M):F[i]=co[i]-1/F[i-1]
    Bk[-1]=co[-1]
    for i in range(M-2,-1,-1):Bk[i]=co[i]-1/Bk[i+1]
    tw=np.array([np.argmin(np.abs(F[:,j]+Bk[:,j]-co[:,j])) for j in range(n)]); del co; V=np.empty((M,n))
    for j in range(n):
        a=tw[j]; w=np.empty(M); w[a]=1
        up=1/F[:a,j][::-1]; w[:a]=np.cumprod(up)[::-1]; w[a+1:]=np.cumprod(1/Bk[a+1:,j]); V[:,j]=w
    del F,Bk
    for j in range(n): V[:,j]/=1-np.minimum(h*h/12*((l[j]+.5)**2+W-2*r**2*E[j]),0.5)
    for j in range(n): V[:,j]*=r/np.sqrt(np.sum((V[:,j]*r)**2)*h)          # u=v sqrt(r), int u^2 dr = int v^2 r^2 dt
    U=V                                            # sum U^2 h =1
    y=Z*r;R1=2*np.exp(-y)*y**1.5;R2=y/np.sqrt(24)*np.exp(-y/2)*y**1.5
    pot=lambda d:(np.cumsum(d)-0.5*d)*h/y+(np.sum(d/y)-np.cumsum(d/y)+0.5*d/y)*h
    p=pot(R1**2)-pot(R2**2)
    def G(kk,d):
        a=np.cumsum(d*y**kk)*h; return 2*np.sum(d*y**(-kk-1)*(a-0.5*d*y**kk*h))*h
    D=2*sum((2*l[j]+1)*q[j]*np.sum(p*U[:,j]**2)*h for j in range(n));X=0.
    for j in range(n):
        L=int(l[j]); d=R2*U[:,j]
        if L>14 and False: continue
        X+=q[j]*(G(L,R1*U[:,j])-(L+1)/(2*L+3)*G(L+1,d)-(L/(2*L-1)*G(L-1,d) if L else 0))
    s=4/3*(D-X); e1=E[(l==0)&(k==0)][0]; e2=E[(l==1)&(k==0)][0]
    print("Z=%6d M=%d lev %3d lmax %d ns %d miss %.0f s(Z)=%.4f (s-s(Z))Z^(2/3)=%.2f [%.2f] dir %.4f exc %.4f lev:%.4f |H-1s 1s|^2=%.6f"%(Z,M,n,l.max(),np.sum(l==0),miss,s,(S-s)*Z**(2/3),C*B0,4/3*D,4/3*X,(Z*Z*.375-(e2-e1))*4/3/Z,(np.sum(R1*U[:,0])*h)**2),flush=True)
if __name__=="__main__":
    for a in sys.argv[1:]:
        x=a.split(":"); run(int(x[0]),int(x[1]),*[float(z) for z in x[2:]])
    print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

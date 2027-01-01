# Heat carried by laminar flow through straight passages, walls at one temperature.
# Units: alpha*G = 1, L = 1, rho c = 1, so U0 = 1. R = heat / (open area * DT * sqrt(k rho c dp/mu)), best size.
# Discrete model: nodes with area a, symmetric conductance matrix K (wall grounded); K U = a; (aU) S' = -K S, S(0)=1.
import numpy as np, resource, sys
from scipy.optimize import brentq, minimize_scalar, minimize, linprog
z=brentq(lambda t:np.exp(t)-1-2*t,1,2); cs=(1-np.exp(-z))/np.sqrt(z); nu=2*(1-np.exp(-z))
print("z %.10f  c* %.10f  nu %.10f"%(z,cs,nu))
a=np.concatenate([np.logspace(-6,3,200001)]); d=nu*a/(z+a)-(1-np.exp(-a)); print("scalar inequality: min gap %.2e at a=%.5f"%(d.min(),a[d.argmin()]))
def best(ar,K,slip=0.0):
    U=np.linalg.solve(K,ar); U=U+slip*U.max(); m=ar*U; D=np.sqrt(m)
    G=np.linalg.inv(K); G=(G+G.T)/2; mu,V=np.linalg.eigh(G*np.outer(D,D)); w=(V.T@D)**2; A=ar.sum()   # inverse operator: large-scale modes accurate
    lam=1/np.maximum(mu,1e-14*mu.max())
    f=lambda lt:-(w*(-np.expm1(-lam*np.exp(lt)))).sum()/A*np.exp(-lt/2)
    l0=np.log(U.max()**2); g=np.linspace(l0-6,l0+6,61); j=np.argmin([f(x) for x in g])
    r=minimize_scalar(f,bounds=(g[max(j-1,0)],g[min(j+1,60)]),method='bounded',options=dict(xatol=1e-9))
    t=np.exp(r.x); Um=U.max()/np.sqrt(t); Uq=(ar*U).sum()/A/np.sqrt(t)
    return -r.fun,Um,Uq,Uq*(1-np.exp(-1/Um**2))      # R, Umax/U0, Umean/U0, lower bound
def radial(edges,d):                                  # d=0 slot, d=1 annulus/pipe; wall at edges[0], no flux at edges[-1]
    e=np.asarray(edges); c=(e[1:]+e[:-1])/2; n=len(c)
    vol=abs(e[1:]**(d+1)-e[:-1]**(d+1))/(d+1); K=np.zeros((n,n))
    K[0,0]+=(c[0]**d if d==0 else 1/abs(np.log(c[0]/e[0]))) if d else 1/abs(c[0]-e[0])
    for i in range(n-1):
        g=1/abs(np.log(c[i+1]/c[i])) if d else 1/abs(c[i+1]-c[i])
        K[i,i]+=g;K[i+1,i+1]+=g;K[i,i+1]-=g;K[i+1,i]-=g
    return vol,K
for n in (200,400):
    y=1-(1-np.linspace(0,1,n+1))**1.0; r=best(*radial(y,0)); q=best(*radial(1-np.linspace(0,1,n+1)*(1-1e-9),1))
    print("n",n,"slot R %.5f Um %.3f Uq %.3f low %.4f | pipe R %.5f"%(r+(q[0],)))
print("wires parallel to the flow (ring cell R/r0):")
for q in (1.2,1.5,2,3,5,10,20,50,100,1e3,1e4,1e6,1e9,1e15):
    x=np.linspace(0,1,401); e=np.exp(np.log(q)*x) if q>3 else 1+(q-1)*x
    r=best(*radial(e,1)); print("  R/r0 %.3g solid %.2e R %.4f  /slot %.3f  Um %.3f Uq %.3f low %.4f"%(q,1/q**2,r[0],r[0]/.5266,*r[1:]))
rng=np.random.default_rng(1)
def graph(p,n):
    ar=np.exp(p[:n]); gw=np.exp(p[n:2*n]); K=np.diag(gw).astype(float); k=2*n
    for i in range(n):
        for j in range(i):
            g=np.exp(p[k]);k+=1;K[i,i]+=g;K[j,j]+=g;K[i,j]-=g;K[j,i]-=g
    return ar,K
top=0;slipmax=0
for n in (2,3,5):
    m=2*n+n*(n-1)//2; b=0
    for t in range(400): b=max(b,best(*graph(rng.normal(0,rng.choice([.5,2,4]),m),n))[0])
    for t in range(3):
        r=minimize(lambda p:-best(*graph(p,n))[0],rng.normal(0,1.5,m),method='Nelder-Mead',options=dict(maxiter=160)); b=max(b,-r.fun)
    print("random networks n=%d best %.6f  (ceiling %.6f) below: %s"%(n,b,cs,b<=cs+1e-9)); top=max(top,b)
def lattice(N,M=None,wall=((0,0),)):                  # periodic N x M grid, listed cells are wall
    M=M or N; idx=-np.ones((N,M),int); W=set(wall); k=0
    for i in range(N):
        for j in range(M):
            if (i,j) not in W: idx[i,j]=k;k+=1
    K=np.zeros((k,k))
    for i in range(N):
        for j in range(M):
            for u,v in ((1,0),(0,1)):
                p,q=idx[i,j],idx[(i+u)%N,(j+v)%M]
                if p>=0: K[p,p]+=1
                if q>=0: K[q,q]+=1
                if p>=0 and q>=0: K[p,q]-=1;K[q,p]-=1
    return np.ones(k),K
for N in (8,16,26): r=best(*lattice(N)); print("plane square lattice of thin wires, grid %d: R %.4f"%(N,r[0]))
c=best(*radial(np.linspace(0,1,201),0),slip=.5)[0]; print("CONTROL wall slip 0.5 (must exceed %.4f): %.4f %s"%(cs,c,"exceeds as it must" if c>cs else "CONTROL FAILED"))
# fins: minimise sum nu_i/(sqrt2 lam_i^(3/4)) with sum nu_i a/(lam_i+a) >= 1-exp(-a); then h <= (1/2)*value*sqrt(ks)(k rho c dp/mu)^(1/4)/sqrt(L)
lam=np.linspace(.3,8,155); ag=np.concatenate([[1e-4],np.linspace(.02,12,400),np.linspace(13,300,60)])
r=linprog(1/(np.sqrt(2)*lam**.75),A_ub=-(ag[:,None]/(lam+ag[:,None])),b_ub=-(1-np.exp(-ag)),bounds=(0,None),method='highs')
print("fins: LP const %.5f"%(r.fun/2),[(round(l,2),round(v,4)) for l,v in zip(lam,r.x) if v>1e-6])
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

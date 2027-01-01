# Best constant Q^2/(k rho U T) with N separate tubes (walls of zero thickness), constant U, touching stores with a moving front in each slab.
# slab n: depth d_n, store share s_n, tubes n..N pass with shares a_{n,j}; tube n feeds store n. units k=rho=U=T=1
# rho s_n (R_n d_n + d_n^2/(2 a_nn)) = 1, R_n = sum_{m<n} d_m/a_{m,n}
import numpy as np
from scipy.optimize import minimize
def value(z,N,full=False):
    z=np.asarray(z); d=np.exp(z[:N]); p=N; S=[];A=[]
    for n in range(N):
        w=np.exp(z[p:p+N-n]-0); p+=N-n; w=w/(1+w.sum()); S.append(1-w.sum()); A.append(w)   # shares of tubes n..N, rest store
    t=[];
    for n in range(N):
        R=sum(d[m]/A[m][n-m] for m in range(n)); t.append(S[n]*(R*d[n]+d[n]**2/(2*A[n][0])))
    q=sum(S[n]*d[n] for n in range(N)); T=max(t)
    return (q*q/T,d/np.sqrt(T),S,A,t) if full else (q,np.array(t))
rng=np.random.default_rng(1)
import sys
for N in map(int,sys.argv[1:]):
    best=None
    for tr in range(3):
        z0=np.concatenate([np.log(np.full(N,1.0/N)),np.zeros(N*(N+1)//2)-np.log(max(1,N/2))])+.2*rng.normal(size=N+N*(N+1)//2)
        r=minimize(lambda z:-np.log(value(z,N)[0]),z0,constraints={'type':'ineq','fun':lambda z:1-value(z,N)[1]},method='SLSQP',options=dict(maxiter=800,ftol=1e-12))
        v=value(r.x,N,True)
        if best is None or v[0]>best[0]: best=v
    print(N,"constant %.5f"%best[0],"pi^2/16=%.5f"%(np.pi**2/16), "| d",np.round(best[1],3),"s",np.round(best[2],3),"a",[list(np.round(a,3)) for a in best[3]] if N<3 else "", flush=True)

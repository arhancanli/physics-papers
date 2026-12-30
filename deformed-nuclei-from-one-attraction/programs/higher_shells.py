#!/usr/bin/env python3
"""Shells N = 1..6: two to four nucleons above the filled core share one real orbital u (Lemma of the paper). Best u, floating point; for even N compared with the round s wave."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import numpy as np, itertools, math, sys, time
from scipy.optimize import minimize
def run(N,lam,Mx):
    K=2*N+4; xg,wg=np.polynomial.hermite.hermgauss(K); s=1/math.sqrt(1+2*lam)
    def h(z):
        H=[np.ones_like(z),math.sqrt(2)*z]
        for n in range(2,N+1): H.append(math.sqrt(2/n)*z*H[-1]-math.sqrt((n-1)/n)*H[-2])
        return np.array(H)
    X,R=np.meshgrid(xg,xg*s,indexing='ij'); hx,hy=h((X+R)/math.sqrt(2)),h((X-R)/math.sqrt(2)); w=np.outer(wg,wg)/math.pi
    T=np.einsum('axr,cxr,bxr,dxr,xr->acbd',hx,hx,hy,hy,w,optimize=True)      # <a|c><b|d> ordering a c ; b d
    orb=lambda n:[o for o in itertools.product(range(n,-1,-1),repeat=3) if sum(o)==n]
    sh=np.array(orb(N)); D=len(sh); core=np.array([o for n in range(N) for o in orb(n)])
    def el(A,C,B,E): 
        r=1.
        for k in range(3): r=r*T[A[:,k][:,None],C[:,k][None,:]][:,:,B[:,k][:,None],E[:,k][None,:]]
        return r      # [a,c,b,d]
    M=np.zeros((D,D))
    for c in core:
        c=c[None]; M+=(4-5*Mx)*el(sh,sh,c,c)[:,:,0,0]+(5*Mx-1)*el(sh,c,c,sh)[:,0,0,:]
    W=el(sh,sh,sh,sh).reshape(D*D,D*D)
    # s wave: rotation invariant polynomial = eigenvector of L^2 with 0: use (a+.a+)^{N/2}
    v=np.zeros(D)
    if N%2==0:
        for i,o in enumerate(sh):
            if all(x%2==0 for x in o): h_=[x//2 for x in o]; v[i]=math.factorial(N//2)/np.prod([math.factorial(x) for x in h_])*math.sqrt(np.prod([float(math.factorial(x)) for x in o]))
        v/=np.linalg.norm(v)
    ad=np.zeros((3,3,D,D)); ix={tuple(o):i for i,o in enumerate(sh)}      # a_a^+ a_b
    for i,o in enumerate(sh):
        for a in range(3):
            for b in range(3):
                if o[b]: p=list(o); c=math.sqrt(p[b]); p[b]-=1; p[a]+=1; ad[a,b,ix[tuple(p)],i]=c*math.sqrt(p[a])
    out=[]
    rng=np.random.default_rng(5)
    for n in (2,4):
        nu=(n-1)/2
        def f(z):
            r=np.linalg.norm(z); u=z/r; P=np.outer(u,u).ravel(); Y=(W@P).reshape(D,D); e=u@M@u+nu*(P@Y.ravel()); g=2*M@u+4*nu*(Y+Y.T)/2@u; g-=u*(u@g); return -e,-g/r
        best=min((minimize(f,rng.normal(size=D) if k else v+1e-3*rng.normal(size=D),jac=True,method='L-BFGS-B',options=dict(maxiter=800)) for k in range(30)),key=lambda r:r.fun)
        u=best.x/np.linalg.norm(best.x); Q=np.einsum('abij,i,j->ab',ad,u,u); q=np.linalg.eigvalsh((Q+Q.T)/2-N/3*np.eye(3)); t2=q@q
        if t2<1e-4: sh_='round' if N%2==0 and (u@v)**2>1-1e-4 else 'no quadrupole'
        else: g_=math.degrees(math.acos(max(-1,min(1,math.sqrt(6)*(q**3).sum()/t2**1.5))))/3; sh_='prolate' if g_<.5 else 'oblate' if g_>59.5 else f'triaxial {g_:.0f}'
        out.append(f"n={n} {sh_} (quanta {np.round(q+N/3,2)})")
    print(f"N={N} M={Mx} a={1/math.sqrt(lam):.2f}: "+" ; ".join(out),flush=True)
for Mx in (0.,.6):
    for N in range(1,7):
        for a in (.5,1.,2.): run(N,1/a**2,Mx)
print("RESULT done")

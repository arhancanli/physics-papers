#!/usr/bin/env python3
# floating point: approximate hexagon solution (phi=0), |G1|^2 = p/q, file for exist.py.  Collocation on one twelfth of the N x N grid.
# usage: gen.py K N Kw p q OUT.npz
import sys,resource,numpy as np
a,c,d=16.,.6,1.07; K,N,Kw,p,q=[int(x) for x in sys.argv[1:6]]; k1=(p/q)**.5
def orbits(K):
    M=[(i,j) for i in range(-2*K,2*K+1) for j in range(-2*K,2*K+1) if i*i+j*j+i*j<=K*K]; seen=set(); out=[]
    for m in sorted(M,key=lambda n:(n[0]**2+n[1]**2+n[0]*n[1],n)):
        if m in seen: continue
        o=set(); s=[m]
        while s:
            x=s.pop()
            if x in o: continue
            o.add(x); s+=[(-x[1],x[0]+x[1]),(x[1],x[0])]
        seen|=o; out.append(sorted(o))
    return out
def grid(N):                                                                  # orbits of grid points under the dual action
    seen=np.zeros((N,N),bool); pts=[]; w=[]
    for x in range(N):
        for y in range(N):
            if seen[x,y]: continue
            o=set(); s=[(x,y)]
            while s:
                z=s.pop()
                if z in o: continue
                o.add(z); s+=[(z[1],(z[1]-z[0])%N),(z[1],z[0])]
            for z in o: seen[z]=True
            pts.append((x,y)); w.append(len(o))
    return np.array(pts),np.array(w)/N**2
pts,wt=grid(N); cs=np.cos(2*np.pi*np.arange(N)/N)
def basis(orb): return np.array([cs[(np.array(o)@pts.T)%N].sum(0) for o in orb])
def newton(z,k,E,Q,sz,tol=1e-13):
    n=len(sz); P=E*wt/sz[:,None]; qq=Q*k*k
    for t in range(40):
        u=z[:n]@E; v=z[n:]@E; w=1/(1+u*u); fh=P@(u*v*w); R=np.r_[-qq*z[:n]-c*z[:n]-4*fh,-d*qq*z[n:]+c*z[:n]-fh]; R[0]+=a
        MA=(P*(v*(1-u*u)*w*w))@E.T; MB=(P*(u*w))@E.T; J=np.block([[np.diag(-qq-c)-4*MA,-4*MB],[c*np.eye(n)-MA,np.diag(-d*qq)-MB]]); dz=np.linalg.solve(J,-R); z=z+dz
        if not np.isfinite(dz).all() or abs(z).max()>1e4: return None
        if abs(dz).max()<tol: break
    return z
def level(K): o=orbits(K); return o,basis(o),np.array([x[0][0]**2+x[0][1]**2+x[0][0]*x[0][1] for x in o],float),np.array([len(x) for x in o],float)
o1,E1,Q1,s1=level(8); n=len(o1); u0=a/5/c
for amp in np.arange(.1,1.3,.05):
    for f in (.9,.7,.5,.3,0.,1.2):
        z=np.zeros(2*n); z[0]=u0; z[n]=a*(1+u0*u0)/(5*u0); z[1]=-amp; z[n+1]=-amp*f; z=newton(z,1.2,E1,Q1,s1,1e-10)
        if z is not None and abs(z[1]+.878)<.01: break
    else: continue
    break
else: sys.exit('no start')
for k in np.linspace(1.2,k1,9): z=newton(z,k,E1,Q1,s1,1e-10)
o2,E2,Q2,s2=level(K); m=len(o2); pos={o[0]:i for i,o in enumerate(o2)}; y=np.zeros(2*m)
for i,o in enumerate(o1): y[pos[o[0]]]=z[i]; y[m+pos[o[0]]]=z[n+i]
z=newton(y,k1,E2,Q2,s2); u=z[:m]@E2; v=z[m:]@E2; del E2
ow=orbits(Kw); W=np.array([(cs[(np.array(o)@pts.T)%N].sum(0)*wt/len(o)*(1/(1+u*u))).sum() for o in ow])
print('K %d orbits %d grid %d c1 %.10f u %.5f..%.5f v %.4f..%.4f tails u %.1e v %.1e w %.1e'%(K,m,len(wt),z[1],u.min(),u.max(),v.min(),v.max(),abs(z[m-20:m]).max(),abs(z[-20:]).max(),abs(W[-20:]).max()))
np.savez(sys.argv[6],m=np.array([o[0] for o in o2]),u=z[:m],v=z[m:],mw=np.array([o[0] for o in ow]),w=W,k2=np.array([p,q]),Rt=np.array(76),lat=0)
print('RESULT gen done rss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

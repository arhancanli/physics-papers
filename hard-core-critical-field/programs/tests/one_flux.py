# Test set one, floating point: the holonomy lemma, the horizontal lift and the flux inequality sqrt|k| <= sqrt(M/2)+sqrt(sum B^2)/(2 pi) (Section 7), and the duality lemma.
import numpy as np, scipy.optimize as so, time
rng=np.random.default_rng(3); pi=np.pi
# 1 plaquette: Omega(2pi-Omega) <= (sum d)^2, d=arccos|<a,b>|, and d^2+beta^2=theta^2 with the horizontal lift
bad=0; tight=9
for it in range(60000):
    N=rng.integers(1,4); n=rng.integers(3,6); s=rng.choice([.05,.3,1,3])
    if it%2: v=rng.normal(size=N)+1j*rng.normal(size=N); P=v+s*(rng.normal(size=(n,N))+1j*rng.normal(size=(n,N)))
    else:
        N=2; ph=2*pi*np.arange(n)/n+s*.1*rng.normal(size=n); th=rng.uniform(0,pi); P=np.stack([np.cos(th/2)*np.ones(n),np.sin(th/2)*np.exp(1j*ph)],1)
    P=P/np.linalg.norm(P,axis=1)[:,None]; z=np.array([np.vdot(P[i],P[(i+1)%n]) for i in range(n)])
    Om=abs(np.angle(np.prod(z))); ell=np.arccos(np.clip(abs(z),0,1)).sum(); q=ell**2-Om*(2*pi-Om)
    bad+=q<-1e-9; 
    if Om>.05: tight=min(tight,ell**2/(Om*(2*pi-Om)))
    a,b=P[0],P[1]; th=np.arccos(np.clip(np.vdot(a,b).real,-1,1))
    if .01<th<3.1:
        c=(b-np.cos(th)*a)/np.sin(th); v=np.vdot(a,c).imag; be=v*th; d=th*np.sqrt(max(0,1-v*v))
        t=np.linspace(0,th,400); g=(np.outer(np.cos(t),a)+np.outer(np.sin(t),c))*np.exp(-1j*v*t)[:,None]
        hor=abs((np.conj(g[:-1])*np.diff(g,axis=0)).sum(1).imag).max(); L=np.linalg.norm(np.diff(g,axis=0),axis=1).sum()
        bad+= abs(L-d)>2e-3 or hor>1e-3 or np.linalg.norm(g[-1]-np.exp(-1j*be)*b)>1e-9 or d*d+be*be>pi**2/4*np.linalg.norm(a-b)**2+1e-9
print("RESULT holonomy lemma: violations",bad,"smallest l^2/(Om(2pi-Om))",round(tight,5))
# 2 flux inequality on the torus L x L
def energy(p,L,N,k,al,be,full=False):
    V=L*L; A=p[:2*V].reshape(2,L,L); q=p[2*V:].reshape(2,N,L,L); psi=q[0]+1j*q[1]; nn=np.sqrt((abs(psi)**2).sum(0)); u=psi/nn
    B=A[0]+np.roll(A[1],-1,0)-np.roll(A[0],-1,1)-A[1]; B=B.copy(); B[0,0]+=2*pi*k
    gA=np.zeros_like(A); gu=np.zeros_like(u); E=0
    for m in (0,1):
        w=np.exp(1j*A[m])*np.roll(u,-1,m+1); df=u-w; E+=(abs(df)**2).sum()
        gu+=2*df-2*np.roll(np.exp(-1j*A[m])*df,1,m+1); gA[m]+=2*(np.conj(df)*(-1j*w)).sum(0).real
    F=(B**2).sum()
    if full: return E,F
    gB=2*B; gF=np.zeros_like(A); gF[0]=gB-np.roll(gB,1,1); gF[1]=np.roll(gB,1,0)-gB
    gp=(gu-u*(np.conj(u)*gu).sum(0).real)/nn
    return al*E+be*F, np.concatenate([(al*gA+be*gF).ravel(),(al*gp.real).ravel(),(al*gp.imag).ravel()])
best={}; t0=time.time()
for L in (4,6,10):
    for N in (1,2,3):
        for k in (1,2,5):
            for be in (.003,.03,.1,.3,3.):
                for rep in range(2):
                    V=L*L; p=np.concatenate([rng.normal(size=2*V)*rng.choice([.1,1,3]),rng.normal(size=2*N*V)])
                    s=so.minimize(energy,p,args=(L,N,k,1.,be),jac=True,method='L-BFGS-B',options=dict(maxiter=400))
                    E,F=energy(s.x,L,N,k,1,be,True); q=(np.sqrt(E/2)+np.sqrt(F)/(2*pi))**2/k
                    if q<best.get((L,N),(9e9,))[0]: best[L,N]=(round(q,4),k,be,round(E,3),round(F,2))
    if time.time()-t0>200: print("time cut at L",L); break
for a in best: print("  L,N",a,"min of (..)^2/|k|, k, weight, E, sumB^2:",best[a])
print("RESULT flux inequality: min ratio",min(b[0] for b in best.values()),"(must be >=1); control 2pi->1.3*2pi:",
      min(((np.sqrt(b[3]/2)+np.sqrt(b[4])/(2*pi*1.3))**2/b[1]) for b in best.values()),"must be <1")
# 3 duality: W_x=<psi_x,(D psi)_x> at the minimum with N=V satisfies W<=D
for L in (4,5):
    V=L*L
    for k in (0,1,3):
        A=rng.uniform(-pi,pi,(2,L,L))*rng.choice([.2,1]); 
        if k: x=np.arange(L); A=np.zeros((2,L,L)); A[1]=2*pi*k/V*x[:,None]; A[0][L-1,:]=-2*pi*k/L*np.arange(L)
        D=np.zeros((V,V),complex); I=lambda i,j:(i%L)*L+j%L
        for i in range(L):
            for j in range(L):
                for m,(a,b) in enumerate(((i+1,j),(i,j+1))):
                    x,y=I(i,j),I(a,b); D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*A[m][i,j]);D[y,x]-=np.exp(-1j*A[m][i,j])
        def f(q):
            q=q.reshape(2,V,V); u=q[0]+1j*q[1]; nn=np.linalg.norm(u,axis=1)[:,None]; u=u/nn; g=2*(D@u); E=(np.conj(u)*g).sum().real/2
            g=(g-u*(np.conj(u)*g).sum(1).real[:,None])/nn; return E,np.concatenate([g.real.ravel(),g.imag.ravel()])
        s=so.minimize(f,rng.normal(size=2*V*V),jac=True,method='L-BFGS-B',options=dict(maxiter=4000,ftol=1e-15,gtol=1e-9)); q=s.x.reshape(2,V,V); u=q[0]+1j*q[1]; u/=np.linalg.norm(u,axis=1)[:,None]
        W=(np.conj(u)*(D@u)).sum(1).real; print("  dual L,k",L,k,"M=%.5f sumW=%.5f 2pi k=%.4f lammin(D-W)=%.1e min W=%.3f"%(s.fun,W.sum(),2*pi*k,np.linalg.eigvalsh(D-np.diag(W))[0],W.min()))
print("END",round(time.time()-t0,1))

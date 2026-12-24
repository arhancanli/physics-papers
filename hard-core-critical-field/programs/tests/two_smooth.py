# Test set two: the calculus of Section 10 with a field and a weight that depend on BOTH coordinates, one flux quantum on the L x L torus: noise of the high modes against (3/4) n^2/(1-delta), inequality (10.6), the mean error of (10.10).
# Control: a rough weight must violate the bound on the noise. Floating point.
import numpy as np, sys, resource, time
def gauge(L,B):                                    # A1, A2 on the L x L torus with real plaquette field B, sum B = 2 pi k: uniform part explicit, rest by the lattice Poisson equation
    Bm=B.mean(); x,y=np.meshgrid(np.arange(L),np.arange(L),indexing='ij'); A2=Bm*x; A1=np.where(x==L-1,-Bm*L*y,0.)
    c=2*np.cos(2*np.pi*np.arange(L)/L)-2; lam=c[:,None]+c[None,:]; lam[0,0]=1; f=np.fft.fft2(B-Bm)/lam; f[0,0]=0; p=np.fft.ifft2(f).real
    return A1-(p-np.roll(p,1,1)),A2+(p-np.roll(p,1,0))
def curl(A1,A2): return A1+np.roll(A2,-1,0)-np.roll(A1,-1,1)-A2
def hop(L,A1,A2):
    n=L*L; s=np.arange(n).reshape(L,L); h=np.zeros((n,n),complex)
    for t,A in ((np.roll(s,-1,0),A1),(np.roll(s,-1,1),A2)): h[s.ravel(),t.ravel()]+=np.exp(1j*A).ravel(); h[t.ravel(),s.ravel()]+=np.exp(-1j*A).ravel()
    return h
def guard(): pass
t0=time.time(); th=1e-3; sig=.9; dl=.1; rng=np.random.default_rng(3)
def sm(z): z=np.clip(z,1e-9,1-1e-9); return 1/(1+np.exp(1/z-1/(1-z)))
def go(L,m,kind):
    x,y=np.meshgrid(np.arange(L),np.arange(L),indexing='ij'); c=2*np.pi/L; B=2*np.pi/L**2*(1+.8*np.cos(c*x)+.6*np.sin(c*y)); A1,A2=gauge(L,B); assert abs(np.exp(1j*curl(A1,A2))-np.exp(1j*B)).max()<1e-9
    n=L*L; h=hop(L,A1,A2); l,u=np.linalg.eigh(h); assert abs(l+l[::-1]).max()<1e-9
    W0=(2+np.cos(c*x)+.5*np.sin(c*y)).ravel() if kind=="smooth" else rng.uniform(.05,3,n); r=W0**-.5
    f=lambda g:(u*g(l))@u.conj().T
    X=(-h)*r[:,None]*r[None,:]; X[np.arange(n),np.arange(n)]+=4*r*r; lo=np.linalg.eigvalsh(X)[0]; del X; W=.98*lo*W0; w=W**.5; S=W.sum(); gam=1e-2/n
    ang=lambda t:np.pi/2*sm((abs(t)-(4-2*m))/m); chi=lambda t:np.sin(ang(t)); ct=lambda t:np.cos(ang(t)); q=lambda t:(2+t)/6
    Ps=lambda t:ct(t)**4*(1+t*t/2)/(36*np.maximum(1-t*t/16,1e-9)); k=(np.arange(1500)+.5)*np.pi/3000; t4=4*np.cos(k)[:,None]*np.cos(k)[None,:]; nn=((Ps(t4)+th)**.5).mean()
    M=f(chi); Q=(M*W[None,:])@M
    gphi=lambda t:((4+gam)/((4+gam)**2-t*t))**.5; TrZ=.5*(W*(np.abs(u)**2@(chi(l)**2*gphi(l)))).sum(); free=.5*(chi(t4)**2*((4)/(16-t4**2))**.5).mean()
    M=f(ct); C=f(q); C*=w[:,None]; C*=w[None,:]; Q2=M@C@M; del C,M; Q+=Q2
    # error of Step 4
    R=f(lambda t:-chi(t)**2*(4-t)/6); R*=w[:,None]; R*=w[None,:]; R+=Q; R-=np.diag(W); Dh=-h; Dh[np.arange(n),np.arange(n)]+=4; R+=(W[:,None]*Dh+Dh*W[None,:])/12; row=np.abs(R).sum(1); e1=(row/W).max(); e2=row.sum()/S; del R
    V=.2/n*(1+.5*np.cos(c*(x+y))).ravel() if kind=="smooth" else np.zeros(n); U=Dh-sig*Q; del Q; U[np.arange(n),np.arange(n)]+=V+gam; guard()
    Pi=f(lambda t:(1-dl)*(4-t)*(t<=4-m)); mn=np.linalg.eigvalsh(U-Pi)[0]; del Pi; mu=np.linalg.eigvalsh(U)[0]
    Y=np.linalg.solve(U,Q2); Y=Q2@Y; del U,Q2; Gi=f(lambda t:nn/(Ps(t)+th)**.5); Gi/=w[:,None]; Gi/=w[None,:]; no=.75*np.sum(Y*Gi.T).real/S; Gd=np.abs(u)**2@((Ps(l)+th)**.5/nn)
    print("%-6s L %2d m %.1f | l_1 L^2/2pi %.3f, sum W/2pi %.3f | error R: max row/W %.3f, mean %.3f | noise of the high modes at sig=.9: %.4f, bound (3/4)n^2/(1-delta) = %.4f | (10.6): smallest eigenvalue of U-(1-delta)D Pi = %.2e, of U %.2e | Tr Z/sum W %.4f, infinite volume %.4f | sum W|G_xx-1|/sum W %.1e | %.0fs"%(kind,L,m,(4-l[-1])*n/2/np.pi,S/2/np.pi,e1,e2,no,.75*nn**2/(1-dl),mn,mu,TrZ/S,free,(W*abs(Gd-1)).sum()/S,time.time()-t0),flush=True); guard()
for m in (1.6,.8):
    for L in (12,18,24,30): go(L,m,"smooth")
print("CONTROL: W rough (random at every site), as large as allowed"); go(24,1.6,"rough")
print("RESULT two_smooth, memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))

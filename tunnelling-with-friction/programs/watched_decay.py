# Watched escape of a particle coupled to ONE oscillator (ladder with one cell, h = 1), test potential, M = 1. Floating point.
# Quantum side : ground state of the closed well (lid), then exact no-click evolution with the detector -i w chi; click rate for several hbar.
# Classical side: least cost 2 d(eps) from the well to the place where the detector begins (U = 2 eps beyond the barrier), and the bounce action S.
# Usage: watched_decay.py ETA EPS HBARS WS N TIME
import numpy as np, sys, resource
from potentials import Test
p=Test(); eta,eps=float(sys.argv[1]),float(sys.argv[2]); hs=[float(v) for v in sys.argv[3].split(',')]; ws=[float(v) for v in sys.argv[4].split(',')]; N0,tm=int(sys.argv[5]),float(sys.argv[6])
g=np.linspace(0,1,200001); qb=g[p.V(g).argmax()]; G=2*eta*np.array([[1.0,-1.0],[-1.0,1.0]]); mass=np.array([1.0,eta])
Uz=lambda x:p.V(x[0])+0.5*x@G@x
def cost(e,level,N,X0=None,T=7.0):          # Newton iteration for the least int (K+U) from 0 to {U = level}
    dt=T/N; t=np.linspace(-T,0,N+1); X=np.outer(1.05/np.cosh(1.2*t)**2,[1.0,0.6]) if X0 is None else X0[0].copy(); mu=0.0 if X0 is None else X0[1]
    GG=G*(e/eta); ms=np.array([1.0,e]) if e>0 else np.array([1.0,1.0]); wg=np.full(N+1,dt); wg[-1]=dt/2; n=2*N
    U=lambda x:p.V(x[0])+0.5*x@GG@x; dU=lambda x:np.r_[p.V1(x[0]),0]+GG@x; d2=lambda x:np.diag([p.V2(x[0]),0.0])+GG
    for it in range(300):
        H=np.zeros((n+1,n+1)); r=np.zeros(n+1)
        for k in range(1,N+1):
            s=slice(2*k-2,2*k); r[s]+=wg[k]*dU(X[k])+ms*(X[k]-X[k-1])/dt; H[s,s]+=wg[k]*d2(X[k])+np.diag(ms)/dt
            if k<N: s2=slice(2*k,2*k+2); r[s]-=ms*(X[k+1]-X[k])/dt; H[s,s]+=np.diag(ms)/dt; H[s,s2]-=np.diag(ms)/dt; H[s2,s]-=np.diag(ms)/dt
        s=slice(n-2,n); c=dU(X[N]); r[s]+=mu*c; H[s,s]+=mu*d2(X[N]); H[s,n]=c; H[n,s]=c; r[n]=U(X[N])-level
        d=np.linalg.solve(H,-r); st=min(1,0.2/max(abs(d[:n]).max(),1e-99)); X[1:]+=st*d[:n].reshape(N,2); mu+=st*d[n]
        if abs(d).max()<1e-11: break
    return 2*(sum(wg[k]*U(X[k]) for k in range(1,N+1))+0.5*np.sum(ms*np.diff(X,axis=0)**2)/dt),X[N].copy(),abs(r).max(),(X,mu)
def rich(level):
    v=[]
    for N in (200,400):
        c=cost(eta/16,level,N)
        for e in np.linspace(eta/16,eta,16)[1:]: c=cost(e,level,N,c[3])
        v.append(c)
    return (4*v[1][0]-v[0][0])/3,v[1][1],v[1][2]
S,xe,rs=rich(0.0); D,xl,rl=rich(2*eps)
print("eta=%.2f eps=%.3f V_b=%.4f: bounce action S=%.5f, turning point (q,xi)=%s, V there %.4f, residual %.0e"%(eta,eps,p.V(qb),S,np.round(xe,3),p.V(xe[0]),rs))
print("least cost to the detector: 2d=%.5f, reached at %s, V there %.4f, residual %.0e; without friction S_0=%.5f"%(D,np.round(xl,3),p.V(xl[0]),rl,2*np.sum(np.sqrt(2*np.clip(p.V(g),0,None)))*g[1]),flush=True)
def quantum(hb,N,a=-1.0,b=2.5,cap=6.0):
    dx=(b-a)/N; x=a+dx*np.arange(N); k=2*np.pi*np.fft.fftfreq(N,dx); Q,X=np.meshgrid(x,x,indexing='ij',sparse=True); KQ,KX=np.meshgrid(k,k,indexing='ij',sparse=True)
    U=p.V(Q)+eta*(X-Q)**2; T=0.5*hb*hb*(KQ**2+KX**2/eta); Lam=np.where(Q>qb,np.clip(2*eps-U,0,None),0.0); chi=np.minimum(1,Lam/eps); Uc=np.minimum(U,cap)
    ap=lambda f:np.fft.ifftn(T*np.fft.fftn(f)).real+(Uc+Lam)*f; f=np.exp(-3*(Q**2+X**2)/(2*hb)); f/=np.linalg.norm(f)
    for rst in range(200):
        vs=[f];al=[];be=[]
        for j in range(24):
            r=ap(vs[-1]); al.append((r*vs[-1]).sum())
            for v in vs: r=r-(r*v).sum()*v
            be.append(np.linalg.norm(r)); vs.append(r/be[-1])
        e,Y=np.linalg.eigh(np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1)); f=sum(Y[j,0]*vs[j] for j in range(24)); f/=np.linalg.norm(f); rn=np.linalg.norm(ap(f)-e[0]*f)
        if rn<2e-14: break
    pp=(chi*f*f).sum(); s=1/(4-4**(1/3)); dt=0.15*hb; n=int(round(tm/dt/4))*4; lam=max(Lam.max(),eps); out=[]
    for w in ws:                              # fourth-order composition of split steps
        W=Uc-1j*w*chi-e[0]; EV=[np.exp(-1j*W*c*dt/hb) for c in (s/2,s,(1-3*s)/2)]; ET=[np.exp(-1j*T*c*dt/hb) for c in (s,1-4*s)]; kin=lambda y,E:np.fft.ifftn(E*np.fft.fftn(y))
        psi=f.astype(complex); acc=0.0; last=(chi*abs(psi)**2).sum(); mk={}
        for i in range(1,n+1):
            for v,t in ((0,0),(1,0),(2,1),(2,0),(1,0)): psi=kin(EV[v]*psi,ET[t])
            psi=EV[0]*psi; cur=(chi*abs(psi)**2).sum(); acc+=0.5*(last+cur)*dt; last=cur
            if i in (n//2,3*n//4,n): mk[i]=2*w/hb*acc
        r1=(mk[n]-mk[n//2])/(tm/2); r2=(mk[n]-mk[3*n//4])/(tm/4); out.append((w,r1,r2/r1,mk[n]/(4/hb*(2*w+lam**2/w)*tm*pp)))
    return e[0],rn,pp,out
bad=0; tab=[]
for hb in hs:
    E,rn,pp,out=quantum(hb,N0); tab.append([pp]+[o[1] for o in out])
    for w,a,late,c in out: bad+=not(c<=1 and abs(late-1)<0.05)
    print("hbar=%.3f E_0=%.5f residual=%.0e weight=%.3e -hbar log(weight)=%.4f"%(hb,E,rn,pp,-hb*np.log(pp))+"".join(" | w=%.1f rate=%.3e late/early=%.3f -hbar log(rate)=%.4f P/bound=%.4f"%(w,a,l,-hb*np.log(a),c) for w,a,l,c in out),flush=True)
H=np.array(hs); A=np.c_[np.ones_like(H),H*np.log(1/H),H]; fit=[np.linalg.lstsq(A,-H*np.log(np.array(c)),rcond=None)[0][0] for c in zip(*tab)]
print("fitted exponent (S + a hbar log(1/hbar) + b hbar): rates %s; compare 2d=%.4f and S=%.4f"%(np.round(fit[1:],4),D,S))
print("RESULT watched_decay bad =",bad," memory MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

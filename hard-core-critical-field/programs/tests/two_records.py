# Test set two: the protocol of Section 7 with a constant weight, simulated record by record (3000 records) on the ring of 4 at T > 0: energy, gain, noise against the formulas; the true entropies against Lemma 5.3; Gaussian domination (4.1) for every single record.
# Statistical errors are given as +-. Floating point. Notation: be = b, Dm = Gamma, G+2TM = Y+Y^*, Vh = R.
import numpy as np, sys, resource
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 5); V=4; n=16
sm=np.array([[0,1],[0,0]],complex).T.copy()*0+np.array([[0,0],[1,0]],complex)      # lowering: |up>=e0 -> |down>=e1
def site(o,x): return np.kron(np.kron(np.eye(2**x),o),np.eye(2**(V-1-x)))
Sm=np.array([site(sm,x) for x in range(V)]); dag=lambda a:np.conj(np.swapaxes(a,-1,-2)); eps=np.array([1,-1,1,-1])
def fn(h,f): e,u=np.linalg.eigh(h); return (u*f(e))@dag(u)
def setup(ph,T):
    h=np.zeros((V,V),complex); H=np.zeros((n,n),complex)
    for x in range(V): y=(x+1)%V; h[x,y]+=np.exp(1j*ph[x]); h[y,x]+=np.exp(-1j*ph[x]); b=np.exp(1j*ph[x])*dag(Sm[x])@Sm[y]; H-=b+dag(b)
    e,u=np.linalg.eigh(H); p=np.exp(-(e-e[0])/T); Z=p.sum(); return h,H,e,u,p/Z,e[0]-T*np.log(Z)
def ent(r): e=np.clip(np.linalg.eigvalsh(r),1e-300,None); return -(e*np.log(e)).sum(-1)
def run(T,nr,ntr,s,be,mu2,ph=None):
    ph=rng.uniform(-np.pi,np.pi,V) if ph is None else ph; h,H,e,u,p,F=setup(ph,T); F0=setup(np.zeros(V),T)[-1]; I=np.eye(V); D=2*I-h; rho=(u*p)@dag(u)
    c1=be/2; c0=1-be; c=c0*I+c1*h; Dm12=fn(D,lambda x:x**-.5); w=rng.exponential(size=V)+.05; w*=.98/np.linalg.eigvalsh(Dm12@np.diag(w)@Dm12).max(); W=np.diag(w)
    S=fn(h,lambda x:np.sqrt(T*T*.5/np.maximum(1-x*x/4,1e-9)*.5+1.4)*.9); ee,uu=np.linalg.eigh(S); wt=dag(uu)@W@uu; Z=uu@(wt/(ee[:,None]+ee[None]))@dag(uu)   # any even S>0 is allowed
    M=Z+mu2*h@Z@h; R=c@S@Z@c+T*M; G=c@W@c; mxx=np.diag(M).real; ds=s/nr; assert abs(M*(eps[:,None]!=eps)).max()<1e-13
    r=np.broadcast_to(rho,(ntr,n,n)).copy(); f=np.zeros((ntr,V),complex); Vh=I.astype(complex)
    grid=[(k+.5)*ds for k in range(nr)]; Vs=[]                                    # Vh' = -Vh K from sigma=0 up (midpoint rule by exact ODE steps)
    for sg in grid:
        K=np.linalg.solve(D-sg*(G+2*T*M),R); a=Vh@(I-ds/2*K+ds*ds/8*K@K); Vs.append(a@K); Vh=Vh@(I-ds*K+ds*ds/2*K@K)
    assert np.linalg.eigvalsh(D-s*(G+2*T*M)).min()>0
    gain=noise=info=dist=0; avg=rho.copy()
    for k in range(nr-1,-1,-1):
        sg=grid[k]; el=np.sqrt(1+sg*mxx); Dm=M/el[:,None]/el[None]; Ts=Vs[k]/el[None]            # T_sigma = Vhat K e^{-lam}
        C=np.array([[np.trace(avg@(Sm[x]@dag(Sm[y])+dag(Sm[y])@Sm[x])).real/2+1j*np.trace(avg@(Sm[x]@dag(Sm[y])+dag(Sm[y])@Sm[x])).imag/2 for y in range(V)] for x in range(V)])
        Ct=C/el[:,None]/el[None]; gain+=ds*np.trace(Ct@(G+2*T*M)).real; noise+=ds/2*np.trace(dag(R)@np.linalg.solve(D-sg*(G+2*T*M),R)@np.linalg.inv(M)).real; info+=2*ds*np.trace(Dm@C).real
        B=[np.exp(1j*ph[x])*dag(Sm[x])@Sm[(x+1)%V] for x in range(V)]; B=[(b+dag(b)) for b in B]; dist+=ds*sum(.5*(Dm[x,x]+Dm[(x+1)%V,(x+1)%V]).real*np.trace(avg@B[x]).real for x in range(V))
        A=fn(Dm,np.sqrt); L=np.einsum('jx,xab->jab',A,Sm); zz=np.zeros((ntr,V),complex)
        for j in range(V):
            for q,X in enumerate((L[j]+dag(L[j]),-1j*(L[j]-dag(L[j])))):
                x,v=np.linalg.eigh(X); r=dag(v)@r@v; P=np.clip(np.einsum('tii->ti',r).real,0,None); P/=P.sum(1,keepdims=True); i=(P.cumsum(1)>rng.random((ntr,1))).argmax(1)
                z=np.sqrt(ds)*x[i]+rng.normal(size=ntr); g=np.exp(-(z[:,None]-np.sqrt(ds)*x[None])**2/4); r=r*g[:,:,None]*g[:,None,:]; r/=np.einsum('tii->t',r).real[:,None,None]; r=v@r@dag(v); zz[:,j]+=z*(1 if q==0 else 1j)
                avg=dag(v)@avg@v; avg=avg*np.exp(-ds*(x[:,None]-x[None])**2/8); avg=v@avg@dag(v)
        f+=(zz@np.linalg.inv(A).T)*.5*np.sqrt(ds)@Ts.T                                       # dw = Dm^{-1/2}(z+iz')sqrt(ds)/2
    EH=np.einsum('tab,ba->t',r,H).real; SS=np.einsum('tab,xba->tx',r,Sm); fD=f@D.T; g=2*np.einsum('tx,tx->t',fD.conj(),SS).real-np.einsum('tx,tx->t',f.conj(),fD).real
    SE=ent(r); st=lambda a:(a.mean(),a.std()/np.sqrt(ntr)); S0=-(p*np.log(p)).sum(); x=EH-g-T*SE-F0
    w_=e[None]-e[:,None]; lr=np.where(abs(w_)<1e-9,1,(w_/T)/np.where(abs(w_)<1e-9,1,np.sinh(w_/T)))
    q1=sum(np.sum(abs(dag(u)@(fn(M,np.sqrt)[j]@Sm.reshape(V,-1)).reshape(n,n)@u)**2*(p[:,None]+p[None])/2*lr) for j in range(V))*2      # exact first-order rate of the information
    c0r=2*np.trace(M@np.array([[np.trace(rho@(Sm[a]@dag(Sm[b])+dag(Sm[b])@Sm[a]))/2 for b in range(V)] for a in range(V)])).real
    print(f"T={T} rounds={nr} s={s}: gain-noise {gain-noise:.4f} measured {st(g)[0]:.4f}+-{st(g)[1]:.4f} | energy loss {dist:.4f} measured {EH.mean()-(e*p).sum():.4f}+-{st(EH)[1]:.4f} | information bound {info:.4f} measured {S0-SE.mean():.4f}+-{st(SE)[1]:.4f} ratio {(S0-SE.mean())/info:.3f} (first order theory {q1/c0r:.3f}) | smallest GD slack of one outcome {x.min():.3f} | F(A)-F(0) {F-F0:.4f} >= {gain-noise-dist-T*info:.4f}",flush=True)
run(.4,24,3000,.12,.08,.2); run(.4,48,3000,.12,.08,.2); run(.8,24,3000,.12,.08,.2); run(.8,48,3000,.12,.08,.2); run(3.,24,3000,.04,.08,.2)
print("RESULT two_records: %d refused, memory %.0f MB"%(0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))

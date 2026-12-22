# Exact tests on one plaquette (4 links, 4 sites), Z_N links, matrices of size N^4: Lemma 3.2 with real twists, Lemma 4.1(a),(c), the replacement
# in Lemma 4.2, and the response of the ground state as a function of the couplings. Not part of the proof. Controls must fail.
import numpy as np, sys, itertools
rng=np.random.default_rng(20261222)
def setup(N):
    w=2*np.pi/N; st=np.array(list(itertools.product(range(N),repeat=4))); F1=np.exp(1j*w*np.outer(np.arange(N),np.arange(N)))/np.sqrt(N)
    F=F1
    for _ in range(3): F=np.kron(F,F1)
    s=np.array([1,1,-1,-1])                     # orientation of the loop 0-1-2-3 : links 01,12,32,03
    X=(st@s)%N                                  # d phi in the phi basis
    inc=np.array([[1,0,0,1],[-1,1,0,0],[0,-1,-1,0],[0,0,1,-1]])   # divergence at the 4 vertices
    Q=(st@inc.T)%N
    return N,w,st,F,X,Q
def W(y,N,b): return sum(np.exp(-(y+N*j)**2/(2*b)) for j in range(-6,7))
def model(S,b,V,J):
    N,w,st,F,X,Q=S; HV=np.diag((Q!=0).sum(1).astype(float))*V; c=np.cos(w*st).sum(1); HJ=-J*(F*c)@F.conj().T
    e,U=np.linalg.eigh(HV+HJ); return e-e.min(),U
def ops(S,b,seq,c,EU,fun=W,mag=None):
    N,w,st,F,X,Q=S; e,U=EU; M=np.eye(len(st),dtype=complex)
    for k,(typ,i,dt) in enumerate(seq):
        M=(U*np.exp(-dt*e))@(U.conj().T@M)
        if typ=='L': M=fun(st[:,i]-c[k],N,b)[:,None]*M
        else: M=(F*(mag or W)(X.astype(float),N,b))@(F.conj().T@M)
    return np.trace(M).real
def seqr(n): return [('L',rng.integers(4),rng.exponential(.5)) if rng.random()<.65 else ('K',0,rng.exponential(.5)) for _ in range(n)]
box=lambda y,N,b: np.where(np.abs((y+N/2)%N-N/2)<=1.0001,1.0,0.03)      # control: bounded support, not positive definite
def run(S,b,V,J,cases):
    N=S[0]; EU=model(S,b,V,J); worst=dict(L1=9.,addL=9.,addK=9.,int_lo=9.,int_hi=9.,anneal=9.); bad=dict(L1c=0,annc=0)
    lat=lambda y,N,b2: W(y,N,b2)
    q=np.arange(-40,41); g=N*N/b; sig=4*np.pi**2/g; thmin=min((np.exp(-sig*q*q/2)*np.cos(x*q)).sum() for x in np.linspace(0,np.pi,400))
    wbar=np.mean(W(np.arange(N),N,b)); e_ok=.9*min(thmin,.9)/(1-min(thmin,.9)*.9)*np.sqrt(2*np.pi*b)/N; e_bad=60*e_ok+2
    for _ in range(cases):
        sq=seqr(rng.integers(3,9)); n=len(sq); c=rng.normal(size=n)*rng.choice([.3,1.5]); r=rng.normal(size=n)*rng.choice([.3,1.5]); z=np.zeros(n)
        Z=lambda s,t,**k: ops(S,b,s,t,EU,**k)
        Z0,Zc=Z(sq,z),Z(sq,c)
        worst['L1']=min(worst['L1'],(Z0*(Z(sq,c+r)+Z(sq,c-r))-2*Zc*Z(sq,r))/Z0**2)
        k=rng.integers(0,n+1); ins=lambda a,v: np.insert(a,k,v)
        sL=sq[:k]+[('L',rng.integers(4),0.)]+sq[k:]; sK=sq[:k]+[('K',0,0.)]+sq[k:]; cn=rng.normal()
        ZL0=Z(sL,ins(z,0)); ZK0=Z(sK,ins(z,0))
        worst['addL']=min(worst['addL'],Zc/Z0-Z(sL,ins(c,cn))/ZL0); worst['addK']=min(worst['addK'],Z(sK,ins(c,0))/ZK0-Zc/Z0)
        for v in (ZL0/Z0,ZK0/Z0): worst['int_lo']=min(worst['int_lo'],v-wbar); worst['int_hi']=min(worst['int_hi'],W(0.,N,b)-v)
        f=lambda e:(lambda y,N,b: e+W(y,N,b)); G=lambda y,N,b: W(y,N,2*b)
        rat=lambda fn: Z(sq,c,fun=fn)/Z(sq,z,fun=fn)
        rg=rat(G); worst['anneal']=min(worst['anneal'],rg-rat(f(e_ok))); bad['annc']+= rg-rat(f(e_bad))<-1e-9
        B0=Z(sq,z,fun=box); bad['L1c']+= (B0*(Z(sq,c+r,fun=box)+Z(sq,c-r,fun=box))-2*Z(sq,c,fun=box)*Z(sq,r,fun=box))/B0**2<-1e-9
    return worst,bad
tot=0
for N,b,V,J in [(3,.6,.7,.5),(3,1.2,.2,1.),(4,.8,1.,.3),(4,1.6,.5,.6),(5,1.5,.8,.4)]:
    w,bad=run(setup(N),b,V,J,60 if N<5 else 12); print('N',N,'b',b,' min slack:',' '.join(f'{k}={v:.1e}' for k,v in w.items()),' controls violated:',bad); tot+=min(w.values())<-1e-9
# ground state response B(h) with twist on all links, monotone in lambda,V (up), K,J (down)
def BB(S,b,l,K,V,J,h,d=1e-3):
    N,w,st,F,X,Q=S
    def E(c):
        D=-l*sum(W(st[:,i]-c[i],N,b) for i in range(4))+V*(Q!=0).sum(1)
        off=(F*(-K*W(X.astype(float),N,b)-J*np.cos(w*st).sum(1)))@F.conj().T
        return np.linalg.eigvalsh(np.diag(D)+off)[0]
    return (E(d*h)+E(-d*h)-2*E(0*h))/d**2
viol=0;cv=0
for t in range(40):
    S=setup(rng.choice([3,4])); b=rng.uniform(.5,2); l,K,V,J=rng.uniform(.2,1.5,4); h=rng.normal(size=4); B=lambda *a: BB(S,b,*a,h); x=B(l,K,V,J)
    viol+=B(1.3*l,K,V,J)<x-1e-5; viol+=B(l,K,1.3*V,J)<x-1e-5; viol+=B(l,1.3*K,V,J)>x+1e-5; viol+=B(l,K,V,1.3*J)>x+1e-5
    y=B(l,-K,V,J); cv+= B(l,-1.5*K,V,J)>y+1e-5        # control: wrong sign of K (N=3 frustrated)
print('ground state monotonicity violations',viol,'of 160 ; control with K<0 violates',cv,'of 40')
print('RESULT','PASS' if tot==0 and viol==0 else 'FAIL')

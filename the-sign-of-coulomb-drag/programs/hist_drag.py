# Second-order Coulomb drag from a histogram over pairs of momenta (k, k'): no energy shell, no root finding. Floating point.
# Golden rule in the electron picture: Gamma.qhat = sum over bands s,s' of int d2k d2k' F_ss' [tau' v' khat' - tau v khat].qhat [f(eps)-f(eps')], eps' = eps + w, w > 0.
# Each histogram cell holds Gamma.qhat/sinh(w/2T), using f(e)-f(e+w) = sinh(w/2T)/(cosh(w/2T)+cosh((e+w/2-mu)/T)). Units eV, nm. Wave = cos(q.r - w t).
import numpy as np, resource
kB=8.617e-5; C0=.0381/.033
class L:
    # kind 'b2' gapped two-band bilayer (half gap u, masses by al), 'm1' monolayer (half gap u), 'b4' four-band Bernal (layer potentials +-u, v4 ratio, dimer energy dl)
    def __init__(s,kind,u=.005,al=0.,m=.033,te=1.,th=1.,p=0.,v4=0.,dl=0.,K=.36,N=200,M=72,seed=1):
        s.k=k=(np.arange(N)+.5)*K/N; s.dk=K/N; s.K=K; z=np.ones_like(k)
        if kind=='b4':
            hv=.673; g1=.381; H=np.zeros((N,4,4)); D=np.zeros((4,4))          # basis A1 B1 A2 B2, angular momenta 0 1 1 2
            for a,b,c in ((0,1,hv),(2,3,hv),(0,2,-v4*hv),(1,3,-v4*hv)): D[a,b]=D[b,a]=c
            H+=D*k[:,None,None]; H[:,1,2]=H[:,2,1]=g1
            for j,x in enumerate((u,u+dl,-u+dl,-u)): H[:,j,j]=x
            w,V=np.linalg.eigh(H); s.e=np.array([w[:,2],w[:,1]]); s.c=np.array([V[:,:,2],V[:,:,1]]); s.mj=(0,1,1,2)
            s.v=np.array([np.einsum('ki,ij,kj->k',c,D,c) for c in s.c])
        else:
            a=(C0*.033/m*k*k if kind=='b2' else .66*k); da=(2*C0*.033/m*k if kind=='b2' else .66*z); E=np.sqrt(a*a+u*u)
            s.e=np.array([E+al*a,-E+al*a]); s.v=np.array([da*(a/E+al),da*(-a/E+al)]); s.mj=(0,2) if kind=='b2' else (0,1)
            x=np.arctan2(a,u*z); s.c=np.array([[np.cos(x/2),np.sin(x/2)],[-np.sin(x/2),np.cos(x/2)]]).transpose(0,2,1)
        s.w=s.v*np.array([te*z,th*z])*(k/.2)**(-p)
        r=np.random.default_rng(seed); s.ph=(np.arange(M)+r.random(M))*np.pi/M; s.dph=np.pi/M
    def n(s,mu,T): return 4/(2*np.pi)*s.dk*(s.k*(fd(s.e[0],mu,T)+fd(s.e[1],mu,T)-1)).sum()
    def mu(s,n,T):
        lo,hi=-.6,.6
        for _ in range(50):
            m=(lo+hi)/2; lo,hi=(m,hi) if s.n(m,T)<n else (lo,m)
        return (lo+hi)/2
    def Pi(s,mu,T): return (s.n(mu+.01*T,T)-s.n(mu-.01*T,T))/(.02*T)
    def hist(s,mus,T,qe,we,parts=False):
        nq,nw=len(qe)-1,len(we)-1; mus=np.atleast_1d(mus); P=4 if parts else 1; R=np.zeros((len(mus),P,nq*nw)); cp=np.cos(s.ph); mj=np.array(s.mj)
        ph=np.exp(1j*np.outer(s.ph,mj))
        for i,k in enumerate(s.k):
            q=np.sqrt(k*k+s.k[:,None]**2-2*k*s.k[:,None]*cp)+1e-12; iq=np.searchsorted(qe,q)-1
            for a in (0,1):
                for b in (0,1):
                    w=s.e[b]-s.e[a,i]; ok=(w>we[0])&(w<we[-1])
                    if not ok.any(): continue
                    kk=s.k[ok,None]; iw=np.searchsorted(we,w[ok])-1; Q=q[ok]; F=abs((ph[None]*(s.c[b][ok]*s.c[a,i])[:,None,:]).sum(-1))**2
                    dw=(s.w[b][ok,None]*(kk-k*cp)+s.w[a,i]*(k-kk*cp))/Q       # [w' khat' - w khat].(k'-k)/q
                    g=F*dw*kk*k; good=(iq[ok]<nq); idx=(iq[ok]*nw+iw[:,None])[good]
                    for c,mu in enumerate(mus):
                        occ=1/(np.cosh(np.minimum(w[ok]/2/T,300))+np.cosh(np.clip((s.e[a,i]+w[ok]/2-mu)/T,-300,300)))
                        R[c,(2*a+b) if parts else 0]+=np.bincount(idx,(g*occ[:,None])[good],nq*nw)
        R=R.reshape(len(mus),P,nq,nw)*s.dk**2*s.dph; return R if parts else R[:,0]
def fd(e,mu,T): return 1/(np.exp(np.clip((e-mu)/T,-300,300))+1)
def edges(K,T,nq=36,nw=26): return np.linspace(0,1.5*K,nq+1),T*(np.linspace(0,np.sqrt(10.),nw+1)**2)+1e-9
def U2(A,ma,B,mb,T,qe,d=4.,kap=4.):
    q=(qe[1:]+qe[:-1])/2; v=9.05/kap/q; x,y=A.Pi(ma,T),B.Pi(mb,T); e=np.exp(-q*d); return (v*e/((1+v*x)*(1+v*y)-v*v*e*e*x*y))**2
def D(h1,h2,u2,qe,we):   # normalised; +1 = drag resistance with the electron-hole sign
    q=(qe[1:]+qe[:-1])/2; W=(u2/q)[:,None]/np.diff(we); return -(W*h1*h2).sum()/np.sqrt((W*h1*h1).sum()*(W*h2*h2).sum())
def ok(c,text):
    print(('ok   ' if c else 'FAIL ')+text,flush=True); BAD.append(not c)
BAD=[]
def done(): peak(); raise SystemExit(1 if any(BAD) else 0)
def peak(): print("peak MB",round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)

# Flux inequality with London's weight (Proposition 5.2), for all real A and unit vectors psi on a strip N x L2 (free ends, direction 2 periodic):
#  (H/g2) Phi <= a sum_b|psi_x-e^{iA}psi_y|^2 + sum B^2/2g2 + H^2 Lon(m)/(2 g2 (1-H/H0)), m^2=2 a kap g2, kap=4/pi^2, 1/H0=1/pi+pi/(g2 a)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from one_common import *
from scipy.optimize import minimize
print("START",time.ctime()); rng=np.random.default_rng(3)
def lon(m2,N): # per unit length of ONE plane strip, both surfaces
    q=1+m2/2-np.sqrt(m2+m2*m2/4); return 2*(q-q**N)/((1-q)*(1+q**N)),q
def make(N,W,M,a,g2,H):
    n2=N*W;n1=(N-1)*W
    def f(v):
        A2=v[:n2].reshape(N,W);A1=v[n2:n2+n1].reshape(N-1,W);p=v[n2+n1:].reshape(2,N,W,M);P=p[0]+1j*p[1]
        nr=np.sqrt((abs(P)**2).sum(-1,keepdims=True));s=P/nr
        B=A1+A2[1:]-np.roll(A1,-1,1)-A2[:-1]   # around the plaquette, orientation: Phi = sum_x2 (A2[N-1]-A2[0])
        c2=(s.conj()*np.exp(1j*A2)[...,None]*np.roll(s,-1,1)).sum(-1);c1=(s[:-1].conj()*np.exp(1j*A1)[...,None]*s[1:]).sum(-1)
        val=2*a*((1-c2.real).sum()+(1-c1.real).sum())+(B**2).sum()/(2*g2)-H/g2*B.sum()
        w=(B-H)/g2; gA2=2*a*c2.imag; gA2[1:]+=w; gA2[:-1]-=w; gA1=2*a*c1.imag+w-np.roll(w,1,1)
        G=np.zeros_like(s); G-=2*a*np.exp(1j*A2)[...,None]*np.roll(s,-1,1); G-=2*a*np.roll(np.exp(-1j*A2)[...,None]*s,1,1)
        G[:-1]-=2*a*np.exp(1j*A1)[...,None]*s[1:]; G[1:]-=2*a*np.exp(-1j*A1)[...,None]*s[:-1]
        gp=(G-s*(s.conj()*G).sum(-1,keepdims=True).real)/nr
        return val,np.r_[gA2.ravel(),gA1.ravel(),gp.real.ravel(),gp.imag.ravel()]
    return f,n2,n1
f,n2,n1=make(4,4,2,.7,1.3,.9); v=rng.normal(size=n2+n1+2*4*4*2); d=rng.normal(size=v.size); e=1e-6
print("gradient check",abs((f(v+e*d)[0]-f(v-e*d)[0])/(2*e)-f(v)[1]@d)<1e-5)
kap=4/np.pi**2; worst=0; ctrl=0
for N,W in ((5,4),(8,6)):
    for ga in (.05,.5,5.,50.):
        a=1.;g2=ga; H0=1/(1/np.pi+np.pi/(g2*a)); row=[]
        for x in (.02,.3,.6,.9):
            H=x*H0; best=0
            for M in (1,3):
                f,n2,n1=make(N,W,M,a,g2,H)
                for start in range(5):
                    v=np.r_[rng.normal(size=n2+n1)*(.05,1.,3.)[start%3],rng.normal(size=2*N*W*M)]
                    if start==3: v=np.r_[np.repeat(np.linspace(-.5,.5,N)*H*(N-1),W),np.zeros(n1),np.ones(2*N*W*M)+.01*rng.normal(size=2*N*W*M)]
                    if start==4: v=np.r_[np.zeros(n2+n1),np.ones(2*N*W*M)]
                    r=minimize(f,v,jac=True,method="L-BFGS-B",options=dict(maxiter=3000,maxfun=4000)); best=min(best,r.fun)
            b=H*H*W*lon(2*a*kap*g2,N)[0]/(2*g2*(1-x)); c=H*H*W*lon(2*a*g2,N)[0]/(2*g2); row.append((float(round(-best/b,4)),float(round(-best/c,4)))); worst=max(worst,-best/b); ctrl=max(ctrl,-best/c)
        print(f"N={N} L2={W} g2a={ga} H0={H0:.4f}: (found/bound, found/London without corrections) at H/H0=.02,.3,.6,.9:",row); mem()
print("RESULT flux inequality worst found/bound",round(worst,4),"(must be <=1); control, kap=1 and no factor:",round(ctrl,4),"(must exceed 1)")
print("END",time.ctime(),"mem",round(mem()))

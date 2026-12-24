# Test set two: the inequalities of Section 7 as inequalities between matrices on the 4 x 4 x 4 torus: random gauge fields, some with flux, rough W <= Delta, three entries of the table. a: smallest eigenvalue of U - (P - s Theta_0 xi) >= 0; b: noise/bound <= 1;
# c1: N_xx/(c_* w) >= 1; c2: integrated diagonal/(s sigma m_0) <= 1; d: algebra, 0; e: integrand minus psi >= 0. Control ctrl: noise against 0.9 x bound must exceed 1. Floating point.
import numpy as np, json, os, sys, resource
from fractions import Fraction as Fr
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 5); L=4; V=L**3
cl={o['T']+','+o['g2']:o for o in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','table.json')))}; idx=lambda a:(a[0]%L)*L*L+(a[1]%L)*L+a[2]%L
sites=[(i,j,k) for i in range(L) for j in range(L) for k in range(L)]; ep=np.array([(-1)**sum(a) for a in sites])
def hop(amp,mode):
    h=np.zeros((V,V),complex)
    for a in sites:
        for mu in range(3):
            b=list(a); b[mu]+=1; ph=amp*rng.normal()
            if mode==1 and mu==1: ph+=2*np.pi/L*a[0]           # flux L per plane, uniform
            h[idx(a),idx(b)]+=np.exp(1j*ph); h[idx(b),idx(a)]+=np.exp(-1j*ph)
    return h
tr=lambda X:np.trace(X).real
worst=dict(a=9.,b=0.,c1=9.,c2=0.,d=0.,e=9.,ctrl=0.)
for key in ('0,1','0.4,100','0.8,1'):
    T=float(key.split(',')[0]); P_=cl[key]; s,be,mu2,jp,y0=[float(Fr(P_[k])) for k in ('s','beta','mu2','jp','y0')]
    c0=1-3*be; c1=be/2; ka=c0**2+c1**2/mu2; j=12**.5
    cf=lambda e:c0+c1*e; mf=lambda e:1+mu2*e*e; Sf=lambda e:np.sqrt(jp*mf(e)*(y0-e*e/36)/(ka*(c0**2/6+(2*c0*c1+6*c1**2)*e*e/36)))
    Hf=lambda e:(ka*cf(e)**2*Sf(e)+2*T*cf(e)**2+T*T*mf(e)/Sf(e))/4
    th=1+T*mf(6)/Sf(6); e0=np.linalg.eigvalsh(hop(0,0)); mean0=lambda f:np.mean(f(e0)); mh=mean0(lambda e:mf(e)/2/Sf(e))
    ys=np.linspace(0,1,4001); S2=Sf(6*np.sqrt(ys))**2; Sb2=max(S2[667],(5*S2[0]+S2[-1])/6, max((S2[i]*(ys[k]-1/6)+S2[k]*(1/6-ys[i]))/(ys[k]-ys[i]) for i in range(0,600,60) for k in range(700,4001,300))); cs=1/2/np.sqrt(Sb2)
    r=min(c0+c1*j,cs/be); G=r*c0-r*r/2+r*c1*j
    for case in range(6):
        h=hop([.1,.6,3.,0.,.3,1.][case],case%2); ev,U=np.linalg.eigh(h); gam=[.05,.02,.1][case%3]
        f=lambda F:(U*F(ev))@U.conj().T
        Pm=f(lambda e:6-e+gam); cm=f(cf); Sv=Sf(ev)
        LLf=lambda X:U@((U.conj().T@X@U)/(Sv[:,None]+Sv[None,:]))@U.conj().T
        v=np.exp(rng.normal(size=V)*[.2,1.5][case%2]); Di=np.linalg.inv(6*np.eye(V)-h+1e-9*np.eye(V)); sv=np.sqrt(v); W=v*0.999/np.linalg.eigvalsh(sv[:,None]*Di*sv[None,:])[-1]
        for t in (np.quantile(W,.02)*.5,np.quantile(W,.3),np.median(W),np.quantile(W,.9)):
            X=np.minimum(W,t); w=s*(W>t)+1e-9; LX=LLf(np.diag(X)+0j); IM=s*(LX+mu2*h@LX@h); D=Pm-s*cm@np.diag(X)@cm-2*T*IM
            Z=LLf(np.diag(w)+0j); M=Z+mu2*h@Z@h; R=cm@f(Sf)@Z@cm+T*M
            worst['d']=max(worst['d'],abs(R+R.conj().T-cm@np.diag(w)@cm-2*T*M).max(),abs(M*(1-np.outer(ep,ep))).max())
            for p in (.1,.5,.9,.99):
                xi=lambda e:t*(6-e+gam)/((1-p)*(6-e+gam)+p*t); worst['a']=min(worst['a'],np.linalg.eigvalsh(D-f(lambda e:6-e+gam-s*th*xi(e)))[0])
            noise=.5*tr(R.conj().T@np.linalg.solve(D,R)@np.linalg.pinv(M,rcond=1e-13,hermitian=True)); 
            kaps=np.geomspace(1e-3,20,60); ph=lambda e,k:Hf(e)*(1/(6-e+gam)+s*th/(1-s*th)*(k+t)/((6-e+gam)*(6-e+gam+k)))
            bd=min((w*np.diag(f(lambda e:ph(e,k))).real).sum() for k in kaps); worst['b']=max(worst['b'],noise/bd); worst['ctrl']=max(worst['ctrl'],noise/(.9*bd))
            on=W>t; worst['c1']=min(worst['c1'],(np.diag(M).real[on]/w[on]).min()/cs); worst['c2']=max(worst['c2'],(np.diag(IM).real/(s*t*mh)).max())
            lam=.5*np.log(1+np.diag(IM).real); el=np.exp(-2*lam); Mz=np.diag(M).real       # worst s_z=j and |B|=1 for the neighbours
            gain=(w*(el*(r*c0-r*r/2+r*c1*j))-3*r*be*w*lam.max()-el*Mz*j/2).sum()
            psi=G/(1+s*t*mh)-1.5*r*be*np.log(1+s*t*mh)-j/2*mh-min(mean0(lambda e:ph(e,k)) for k in kaps)
            worst['e']=min(worst['e'],(gain-noise)/w.sum()-psi)
print({k:float('%.4g'%v) for k,v in worst.items()},'(a>=0, b<=1, c1>=1, c2<=1, d=0, e>=0; ctrl = noise against 0.9 x bound)')
print("RESULT two_matrix: %d refused, memory %.0f MB"%(0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))

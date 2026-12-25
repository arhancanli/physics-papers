# usage: a3_bound_check.py SEED NUMBER [control]; control: Frank-Tamm with the local-field factor ((n^2+2)/3)^2, which must fail
# exact D (residues of the unreduced response, floating point) against the bound, random cases
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi
from crystal import Crystal
import bound
def Dex(cr,ainv,w,v,b,nphi=6,ph0=.37):
    n2=1+4*pi/(ainv-4*pi/3); tot=0; dev=0
    for ph in (np.arange(nphi)+ph0)*2*pi/nphi:
        d=np.array([np.cos(ph),np.sin(ph)]); N=lambda s: ainv*np.eye(3)-cr.M(np.array([*(np.sqrt(s)*d),w/v]),w)
        for j in (0,1):
            s=w*w*(n2-1/v**2); ok=False
            s=max(s,1e-6*w*w)
            for _ in range(12):      # Newton for the j-th eigenvalue
                h=1e-3*s; lam,U=np.linalg.eigh(N(s)); u=U[:,j]; dN=(N(s+h)-N(s-h))/(2*h); g=u@dN@u; ds=-lam[j]/g
                if s+ds<=0:
                    if s<2e-7*w*w: break
                    s=s/20; continue
                s+=ds
                if abs(ds)<1e-10*w*w: ok=True; break
            if ok: tot+=abs(np.vdot(u,cr.f(np.sqrt(s)*d,w,v,b)))**2/g; dev=max(dev,abs((s+(w/v)**2)/w**2-n2))
    return tot*2*pi/nphi/(8*pi*pi),dev
if __name__=='__main__':
    ctl='control' in sys.argv; rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2]); bad=0; big=[0,0]; done=0
    for r0 in (.4,.2,.1):
        cr=Crystal(r0,12 if r0>.15 else 16)
        for _ in range(N):
            n=rng.uniform(1.1,2.4); w=np.exp(rng.uniform(np.log(.005),np.log(.1))); v=rng.choice([rng.uniform(1/n,.9999),min(.9999,(1+rng.exponential(.02))/n)]); b=rng.uniform(-.5,.5,2)
            e=bound.E(w,n,r0,v,bound.ebfield(r0,np.hypot(*b)))
            if e is None: continue
            tau,hi,lo,eta,kap=e; D,dev=Dex(cr,4*pi/3+4*pi/(n*n-1),w,v,b); x=D-max(tau,0)*(((n*n+2)/3)**2 if ctl else 1); done+=1
            r=(x/hi if x>0 else -x/max(lo,1e-300)); bad+=(r>1) or dev>eta*1.0001; big=[max(big[0],r),max(big[1],dev/eta)]
    print(f'RESULT a3 {"PASSED" if bad==0 else "FAILED"}: {done} cases, violations {bad}, largest |error|/bound {big[0]:.3f}, largest index deviation/eta {big[1]:.3f}, MB {guard.mem():.0f}')

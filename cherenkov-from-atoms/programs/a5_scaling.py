# test: static norm over the zone; threshold; intensity against Frank-Tamm for several paths, speeds, atom sizes
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi
from crystal import Crystal
def D(cr,ainv,w,v,b,nphi=12):        # w(omega)/(q^2 omega) by residues of f*(1/alpha-M)^{-1}f, no reduction used
    tot=0; kmax=0; roots=0
    n2=1+4*pi/(ainv-4*pi/3)
    for ph in (np.arange(nphi)+0.37)*2*pi/nphi:
        d=np.array([np.cos(ph),np.sin(ph)])
        Nf=lambda s: ainv*np.eye(3)-cr.M(np.array([*(np.sqrt(s)*d),w/v]),w)
        for j in (0,1):              # the two lowest eigenvalues of N change sign
            g=lambda s: np.linalg.eigvalsh(Nf(s))[j]
            s0=w*w*(n2-1/v**2); lo=max(s0-0.3*w*w,0); hi=s0+0.3*w*w
            if hi<=0 or g(lo)>0 or g(hi)<0: continue
            for _ in range(60):
                m=(lo+hi)/2
                if g(m)>0: hi=m
                else: lo=m
                if hi-lo<1e-13*w*w: break
            s=(lo+hi)/2; lam,U=np.linalg.eigh(Nf(s)); u=U[:,j]; h=1e-4*s+1e-9
            dN=(Nf(s+h)-Nf(s-h))/(2*h) if s>h else (Nf(s+h)-Nf(s))/h
            tot+=abs(np.vdot(u,cr.f(np.sqrt(s)*d,w,v,b)))**2/(u@dN@u); roots+=1
            kmax=max(kmax,abs(np.sqrt((s+(w/v)**2)/n2)/w-1))
    return tot*2*pi/nphi/(8*pi*pi),roots,kmax
if __name__=='__main__':
    cr=Crystal(0.2)
    rng=np.random.default_rng(1); mx=0
    for K in [np.array([pi,pi,1e-9]),np.array([1e-6,0,0]),np.array([pi,pi,pi])]: print('static eig',K.round(3),np.linalg.eigvalsh(cr.static(K)).round(5))
    for K in rng.uniform(-pi,pi,(400,3)): mx=max(mx,np.linalg.eigvalsh(cr.static(K))[-1])
    print('largest static eigenvalue over 400 random K:',round(mx,4),'(bound 5.45)')
    for n in (1.5,1.33):
        ainv=4*pi/3+4*pi/(n*n-1)
        for r0 in (0.35,0.1):
            cr=Crystal(r0,14 if r0>0.2 else 20)
            for w in (0.2,0.05):
                for v in (0.999,0.8,1.01/n):
                    row=[D(cr,ainv,w,v,np.array(b),4) for b in ((.5,.5),(.3,.1),(.02,.03))]
                    ft=1-1/(n*v)**2
                    print(f'n={n} r0={r0} w={w} v={v:.4f} FT={ft:.6f} D-FT:',*(f'{x[0]-ft:+.2e}' for x in row),'roots',row[0][1],f'index dev {row[0][2]:.1e}')
    print('mem MB',round(guard.mem()))

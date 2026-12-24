# Floating point only, used by check_raw.py and figure.py: branch of even one-pulse states in zeta, spectrum in the even and odd sectors
import numpy as np, sys, resource
hb=1.054571817e-34; c=299792458.; w0=2*np.pi*c/1553e-9
g=hb*w0**2*c*0.9e-20/(1.37**2*5.6e-13); kap=2*np.pi*450e3
print('g=%.4e rad/s  f^2 per W (eta=1/2)=%.1f  f(5mW)=%.4f f(30mW)=%.3f d2=%.6f'%(g,8*g*.5/(kap**2*hb*w0),(8*g*.5*5e-3/(kap**2*hb*w0))**.5,(8*g*.5*3e-2/(kap**2*hb*w0))**.5,16/450))
d=8/225; f=float(sys.argv[1]) if len(sys.argv)>1 else 2.8; N=int(sys.argv[2]) if len(sys.argv)>2 else 200
M=4*N+4
ph=2*np.pi*np.arange(M)/M; K=np.arange(N+1)
def syn(a):   # a_k k=0..N even complex -> grid
    b=np.zeros(M,complex); b[:N+1]=a; b[-N:]=a[1:][::-1]; return np.fft.ifft(b)*M
def ana(u,m=None): 
    b=np.fft.fft(u)/M; return b
def cm(q,par):  # q full fft coefs (even) -> matrix on sector
    idx=np.arange(N+1); A=q[(idx[:,None]-idx[None,:])%M]; B=q[(idx[:,None]+idx[None,:])%M]
    if par==0:
        C=A+B; C[:,0]=q[idx]; return C
    return (A-B)[1:,1:]
def L(u,z,par):
    q1=ana(2j*abs(u)**2); q2=ana(1j*u**2); k=K if par==0 else K[1:]
    D=np.diag(-1-1j*z-1j*d*k**2.0)
    a=D+cm(q1,par); b=cm(q2,par)
    q1c=ana(-2j*abs(u)**2); q2c=ana(-1j*np.conj(u)**2)
    return np.block([[a,b],[cm(q2c,par),np.conj(D)+cm(q1c,par)]])
def F(a,z):
    u=syn(a); r=ana(1j*abs(u)**2*u)[:N+1]; r=r+(-1-1j*z-1j*d*K**2.0)*a; r[0]+=f; return r
def newton(a,z,it=30):
    for i in range(it):
        r=F(a,z); J=L(syn(a),z,0); s=np.linalg.solve(J,np.concatenate([r,np.conj(r)]))[:N+1]
        a=a-s
        if abs(s).sum()<1e-11: return a,i
    return None,it
def bg(z):
    r=np.roots([1,-2*z,1+z*z,-f*f]); r=min(x.real for x in r if abs(x.imag)<1e-9); return f/(1+1j*(z-r))
if __name__=='__main__':
    p=np.where(ph>np.pi,ph-2*np.pi,ph)
    z=6.0; cs=np.sqrt(8*z)/(np.pi*f); th=np.arccos(cs)
    best=None
    for s in (1,-1):
        u=bg(z)+np.sqrt(2*z)*np.exp(1j*s*th)/np.cosh(p*np.sqrt(z/d))
        a,i=newton(ana(u)[:N+1],z)
        if a is None or abs(a[1:]).max()<1e-3: print(s,'no pulse'); continue
        ee=np.linalg.eigvals(L(syn(a),z,0)); print('phase sign',s,'it',i,'max Re even',ee.real.max(),'norm',abs(syn(a)).max())
        if ee.real.max()<0: best=a
    a0=best
    for dz in (0.25,-0.25):
        a=a0; z=6.0; pr=None
        while True:
            u=syn(a); e0=np.linalg.eigvals(L(u,z,0)); e1=np.linalg.eigvals(L(u,z,1))
            off=lambda e: sorted([x for x in e if x.real>-1+1e-4],key=lambda x:-x.real)[:5]
            print('z=%.3f peak %.3f l1 %.2f tail %.1e even:'%(z,abs(u).max(),abs(a[0])+2*abs(a[1:]).sum(),abs(a[-1])),' '.join('%.4f%+.4fi'%(x.real,x.imag) for x in off(e0)),' odd:',' '.join('%.4f%+.4fi'%(x.real,x.imag) for x in off(e1)))
            z+=dz; g0=a if pr is None else 2*a-pr
            b,i=newton(g0,z)
            if b is None or abs(b-a).sum()>3 or abs(b[1:]).max()<1e-3: 
                z-=dz; dz/=2
                if abs(dz)<0.004: break
                pr=None; continue
            pr,a=a,b
            if z<3.5 or z>11: break
    print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

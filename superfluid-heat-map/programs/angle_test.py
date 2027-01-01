# Independent test of the identity for weak scatterers with angle dependence: angles theta_p from Newton, K from the Hessian, and x also from a finite phase gradient.
import numpy as np, resource
N=192; t=(np.arange(N)+.5)*2*np.pi/N
def setup(a,kind,G):
    n=np.exp(a*np.cos(4*t)); n/=n.sum(); v=np.cos(t)*np.exp(-.5*a*np.cos(4*t)); q=t[:,None]-t
    W=np.ones((N,N)) if kind=='point' else np.exp((np.cos(q)-1)/kind**2)
    W=W*G/(n@W@n); return n,v,np.cos(2*t),W
def theta(o,n,D,W,z):                          # o may be complex (phase gradient)
    for _ in range(60):
        d=z[:,None]-z; C=W*np.cos(d)*n; r=o*np.sin(z)-D*np.cos(z)+(W*np.sin(d))@n; J=np.diag(o*np.cos(z)+D*np.sin(z)+C.sum(1))-C; s=np.linalg.solve(J,r); z=z-s
        if abs(s).max()<1e-13: break
    return z,J
x_,w_=np.polynomial.legendre.leggauss(48); x_=(x_+1)/2; w_=w_/2
def run(a,kind,G):
    n,v,D,W=setup(a,kind,G); sc=1+G; z=np.arctan(D/(3*sc)); X=Y=X2=0.; Q=1e-3; v2=n@v**2
    for s,q in zip(x_[::-1],w_[::-1]):
        o=sc*s*s/(1-s); do=sc*q*(2*s-s*s)/(1-s)**2; z,J=theta(o+0j,n,D,W,z.astype(complex)); S=np.sin(z); Y+=do*(n@(S*np.linalg.solve(J,S))).real; X+=do*(n@(v*S*np.linalg.solve(J,v*S))).real/v2
        zq,_=theta(o+1j*v*Q,n,D,W,z); X2+=do*(-(1j*(n*v)@np.cos(zq)).real/Q)/v2
    z0,_=theta(1e-10+0j,n,D,W,z); return X,(n@np.cos(z0)).real,Y,X2
for a in (0.,.8):
    for kind in ('point',1.,.3):
        for G in (.6,1.):
            X,y,Y,X2=run(a,kind,G); print('a=%.1f %-5s rate %.1f: x=%.5f  y=%.5f  1-y-int=%.1e  x from finite phase gradient - x=%.1e  x+y=%.4f'%(a,kind,G,X,y,1-y-Y,X2-X,X+y))
n,v,D,W=setup(0.,.12,4000.); X,y,Y,X2=run(0.,.12,4000.); print('end slope, narrow forward scattering on the circle: %.3f (small-angle limit 1.4122)'%(X/(1-y)))
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

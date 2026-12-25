# separate program: finite bundle of atomic chains (chains along z, infinite), real-space retarded dipole fields, atoms with absorption.
# (1) solves the coupled dipoles for a charge on the path b+vt z; loss = q * (field of the dipoles at the charge), no reciprocity used
# (2) infinite crystal: integral over the zone of Im f*(z-M)^{-1}f with the same absorption (crystal.py)
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(95)
import numpy as np
from math import pi
from scipy.special import kv
from crystal import Crystal
def gball(x): return 3*(np.sin(x)-x*np.cos(x))/x**3
def chain_field(rho,w,kz,mmax=6):
    """field tensor at lateral distance rho (vector) of a chain of dipoles p e^{i kz R}, at z=0: sum over G_z, (w^2+grad grad) of 2 K_0(kap rho) e^{i k z}"""
    r=np.hypot(*rho); T=np.zeros((3,3),complex); n=np.array([rho[0]/r,rho[1]/r,0]); ez=np.array([0,0,1.]); P2=np.diag([1.,1,0])
    for m in range(-mmax,mmax+1):
        k=kz+2*pi*m; ka=np.sqrt(k*k-w*w)
        if ka*r>40: continue
        K0,K1=kv(0,ka*r),kv(1,ka*r); d1=-ka*K1; d2=ka*ka*(K0+K1/(ka*r))
        T+=2*(w*w*K0*np.eye(3)+d2*np.outer(n,n)+d1/r*(P2-np.outer(n,n))+1j*k*d1*(np.outer(n,ez)+np.outer(ez,n))-k*k*K0*np.outer(ez,ez))
    return T
def self_chain(w,kz,N=60000):
    """same chain, atom at 0 without itself: sum over R!=0 of the retarded dipole tensor times e^{i kz R}, tail by averaging of partial sums"""
    R=np.arange(1,N+1.); ph=np.exp(1j*w*R)*2*np.cos(kz*R)
    t=ph*(w*w/R+1j*w/R**2-1/R**3); l=ph*(-2j*w/R**2+2/R**3)
    def S(a):
        s=np.cumsum(a); 
        for _ in range(3): s=s[-30000:]; W=np.hanning(len(s)); s=np.array([(s*W).sum()/W.sum()])
        return s[0]
    return np.diag([S(t),S(t),S(l)])
def self_ball(w,r0,n=4000):
    """dynamic self field (2/3) w^2 <<e^{iwr}/r>> for two points of the ball: pair density of the distance s=r/r0: 3 s^2-(9/4)s^3+(3/16)s^5"""
    s=(np.arange(n)+.5)*2/n; dens=3*s**2-2.25*s**3+s**5*3/16
    return (2/3)*w*w*(dens*np.exp(1j*w*r0*s)/(r0*s)).sum()*2/n, dens.sum()*2/n
def solve(A,f):                      # GMRES without extra copies of the matrix is not needed: plain elimination in place, blocks of rows
    n=len(f); x=f.astype(np.complex128); A=A.astype(np.complex64)
    y=np.zeros(n,np.complex128); r=x.copy(); Dg=np.diag(A).copy()
    # restarted GMRES(60), matrix used by products only
    for _ in range(40):
        be=np.linalg.norm(r)
        if be<1e-7*np.linalg.norm(x): break
        m=60; V=np.zeros((m+1,n),np.complex64); Hh=np.zeros((m+1,m),complex); V[0]=r/be
        for j in range(m):
            wv=A@V[j]
            for _2 in (0,1):
                h=V[:j+1].conj()@wv; wv=wv-h@V[:j+1]; Hh[:j+1,j]+=h
            Hh[j+1,j]=np.linalg.norm(wv); V[j+1]=wv/Hh[j+1,j]
        e=np.zeros(m+1,complex); e[0]=be; y+=np.linalg.lstsq(Hh,e,rcond=None)[0]@V[:m]; r=x-A@y.astype(np.complex64)
    return y
def run(w,v,b,r0,ainv,delta,L):
    kz=w/v; z=ainv-1j*delta; g=gball(w*r0); ka=np.sqrt(kz*kz-w*w)
    pos=[(i,j) for i in range(-L,L+1) for j in range(-L,L+1)]; n=len(pos)
    tab={}
    for i in range(-2*L,2*L+1):
        for j in range(-2*L,2*L+1):
            if (i,j)!=(0,0): tab[i,j]=g*g*chain_field((i,j),w,kz)
    sb,nor=self_ball(w,r0); D=z*np.eye(3)-sb*np.eye(3)-g*g*self_chain(w,kz)
    A=np.zeros((3*n,3*n),np.complex64)
    for a,(i,j) in enumerate(pos):
        for c,(k,l) in enumerate(pos): A[3*a:3*a+3,3*c:3*c+3]=D if a==c else -tab[i-k,j-l]
    # field of the charge (q=1): line of current: E = (1/v)[..] 2 K_0(ka rho): E_z = 2i w (1-1/v^2) K_0, E_perp = (2 ka/v) K_1 rho^
    f=np.zeros(3*n,np.complex64)
    for a,(i,j) in enumerate(pos):
        r=np.array([i-b[0],j-b[1]]); rr=np.hypot(*r)
        f[3*a:3*a+2]=g*2*ka/v*kv(1,ka*rr)*r/rr; f[3*a+2]=g*2j*w*(1-1/v**2)*kv(0,ka*rr)
    p=solve(A,f)
    # field of the dipoles at the charge: z component at z=vt averaged over a period = term G_z=0 only
    Ez=0
    for a,(i,j) in enumerate(pos):
        r=np.array([b[0]-i,b[1]-j]); rr=np.hypot(*r); K0,K1=kv(0,ka*rr),kv(1,ka*rr)
        Ez+=g*2*(1j*kz*(-ka*K1)*(r@p[3*a:3*a+2])/rr+(w*w-kz*kz)*K0*p[3*a+2])
    return -Ez.real/(pi*w), (w/pi*np.vdot(f,p).imag)/w, nor
def zone(w,v,b,r0,ainv,delta,n=24):
    cr=Crystal(r0,12); x=(np.arange(n)+.5)/n*2*pi-pi; t=0
    for kx in x:
        for ky in x:
            K=np.array([kx,ky,w/v]); f=cr.f(K[:2],w,v,np.array(b)); t+=np.vdot(f,np.linalg.solve((ainv-1j*delta)*np.eye(3)-cr.M(K,w),f)).imag
    return t/n**2/pi
if __name__=='__main__':
    n=1.5; ainv=4*pi/3+4*pi/(n*n-1)
    for w,v,b,r0,de in ((.8,.8,(.5,.5),.3,3.),(.8,.8,(.3,.1),.2,3.),(.8,.5,(.4,.2),.3,2.)):
        a=[run(w,v,b,r0,ainv,de,L) for L in (4,6,8)]; print("MB",round(guard.mem()),flush=True)
        print(f'w={w} v={v} b={b} r0={r0} absorption {de}: force on the charge, L=4,6,8:',*(f'{x[0]:.5f}' for x in a),'| work on dipoles',f'{a[-1][1]:.5f}','| zone integral',f'{zone(w,v,b,r0,ainv,de):.5f}',f'(pair density norm {a[0][2]:.6f})')
    print('MB',round(guard.mem()))

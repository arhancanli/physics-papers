# Tests in the angle representation; shares no code with charge_basis.py.  About 10 seconds.
# path measure on a grid of angles, transfer matrices, ring of 3 or 4 rotors with M-point angles; heat kernel weights.
import numpy as np, itertools
rng=np.random.default_rng(3)
M=8; n=4; th=2*np.pi*np.arange(M)/M; eps=.12; U=1.2; J=1.
k=np.arange(-40,41); g=np.array([[np.sum(np.exp(-eps*U/2*k**2)*np.cos(k*(a-b))) for b in th] for a in th]); g/=g.sum(1)[0]
conf=np.array(list(itertools.product(range(M),repeat=n))); u=np.exp(1j*th)[conf]; bonds=[(i,(i+1)%n) for i in range(n)]
def kin(v):
    v=v.reshape((M,)*n)
    for a in range(n): v=np.moveaxis(np.tensordot(g,v,axes=(1,a)),0,a)
    return v.ravel()
def lam(A,h):   # top eigenvalue of the symmetric one-step transfer operator W^(1/2) g W^(1/2)
    w=np.exp(-eps*J/4*sum(abs(u[:,x]-np.exp(1j*a)*u[:,y]-z)**2 for (x,y),a,z in zip(bonds,A,h))); v=np.ones(len(u)); q=0
    for i in range(400):
        v2=w*kin(w*v); q2=np.linalg.norm(v2)/np.linalg.norm(v); v=v2/np.linalg.norm(v2)
        if abs(q2-q)<1e-13: break
        q=q2
    return -np.log(q2)/eps, v
E0,v0=lam([0]*n,[0]*n); worst=9; ctl=9
for tr in range(24):
    A=rng.uniform(-3,3,n)*(tr%3>0); z=(rng.normal(size=n)+1j*rng.normal(size=n))*[.05,.3,1][tr%3 if tr<12 else (tr//3)%3]
    h=[z[x]-np.exp(1j*a)*z[y] for (x,y),a in zip(bonds,A)]; worst=min(worst,lam(A,h)[0]-E0)
print("Gaussian domination, grid of angles: smallest E(A,h)-E(0,0) = %.2e (must be >= 0)"%worst)
# control: replace the covariant difference by the plain one. A = pure gauge, h = plain difference of a locked configuration
f=np.array([0,1.2,2.4,1.2]); A=[f[x]-f[y] for x,y in bonds]; v=np.exp(1j*f); h=np.array([v[x]-v[y] for x,y in bonds])
def lam_plain(A,h):
    w=np.exp(-eps*J/4*(sum(abs(u[:,x]-np.exp(1j*a)*u[:,y])**2-2*np.real(np.conj(z)*(u[:,x]-u[:,y]))+abs(z)**2 for (x,y),a,z in zip(bonds,A,h)))); w0=np.ones(len(u))
    for i in range(400): w0=w*kin(w*w0); q=np.linalg.norm(w0); w0/=q
    return -np.log(q)/eps
cp=lam_plain(A,h)-E0; print("control with the plain difference: E-E(0) = %.3f (must be negative)"%cp)
# two-sided twist bound and scaling with this program
D=lambda p:lam([p/n]*n,[0]*n)[0]-E0
d1,d2,d4=D(np.pi/4),D(np.pi/2),D(np.pi); print("D(pi/4),D(pi/2),D(pi) =",round(d1,5),round(d2,5),round(d4,5)," D(2x)<=4D(x):",d2<=4*d1,d4<=4*d2)
# truncated correlation of neutral observables versus product of two-point functions, Trotter ground state
def T(v,w): return w*kin(w*v)
w=np.exp(-eps*J/4*sum(abs(u[:,x]-u[:,y])**2 for x,y in bonds)); lamb=np.exp(-eps*E0); m=0
for (x,y) in ((0,1),(0,2)):
    O=u[:,x]*u[:,y].conj(); a=O*v0; b=u[:,x]*v0; c=u[:,y]*v0; g0=np.vdot(v0,a).real
    ra,rb,rc=a.copy(),b.copy(),c.copy()
    for s in range(1,25):
        f=lambda r:(T(r.real,w)+1j*T(r.imag,w))/lamb
        ra,rb,rc=f(ra),f(rb),f(rc); m=max(m,(np.vdot(a,ra).real-g0**2)/(np.vdot(b,rb).real*np.vdot(c,rc).real))
print("truncated correlation / product of two-point functions, largest: %.4f (<=1)"%m); ok=worst>=-1e-9 and cp<0 and d2<=4*d1 and d4<=4*d2 and m<=1; print("RESULT all conditions hold" if ok else "FAILED"); import sys; sys.exit(0 if ok else 1)

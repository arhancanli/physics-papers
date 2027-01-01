# Theorem 3 by exact diagonalisation: two rings of 4 sites with flux, random site potentials, interaction inside a layer, positive W. And the screening factor of Theorem 2.
import numpy as np, resource
r=np.random.default_rng(7); n=4; D=2**(2*n)
def ann(j):
    a=np.array([[0,1.],[0,0]]); z=np.diag([1.,-1]); o=np.eye(1)
    for i in range(2*n): o=np.kron(o,z if i<j else a if i==j else np.eye(2))
    return o
c=[ann(j) for j in range(2*n)]; h=[x.T@x-.5*np.eye(D) for x in c]; bonds=[(0,1),(2,1),(2,3),(0,3)]
def run(mir=True,pos=True,hop2=0.,beta=3.):
    t=r.normal(size=4)+1j*r.normal(size=4); u=r.normal(size=n); V=r.normal(size=(n,n)); V=(V+V.T)/2; M=r.normal(size=(n,n)); W=M.T@M if pos else -(M.T@M); u2=-u if mir else r.normal(size=n)
    H=np.zeros((D,D),complex); J=[[],[]]
    for l in (0,1):
        for (x,y),tt in zip(bonds,t): A=tt*c[x+n*l].T@c[y+n*l]; H+=A+A.conj().T; J[l].append(1j*(A-A.conj().T))
        A=hop2*c[n*l].T@c[2+n*l]; H+=A+A.T
        for x in range(n):
            H+=(u if l==0 else u2)[x]*h[x+n*l]
            for y in range(x): H+=V[x,y]*h[x+n*l]@h[y+n*l]
    for x in range(n):
        for y in range(n): H+=W[x,y]*h[x]@h[n+y]
    e,S=np.linalg.eigh(H); e=e-e[0]; p=np.exp(-beta*e); J=[[S.conj().T@j@S for j in q] for q in J]; out=[]
    for m in (1,3):
        w=2*np.pi*m/beta; k=(p[None,:]-p[:,None])/(1j*w+e[:,None]-e[None,:])/p.sum(); Lm=np.array([[np.sum(a*k*b.T) for b in J[1]] for a in J[0]]); s=abs(Lm).max()
        out.append((np.linalg.eigvalsh((Lm+Lm.conj().T)/2)[0]/s,abs(Lm.imag).max()/s,abs(Lm-Lm.T).max()/s))
    return out
bad=0
for name,kw in (("mirror",{}),("CONTROL potentials not mirrored",dict(mir=False)),("CONTROL attraction",dict(pos=False)),("CONTROL hopping inside one class",dict(hop2=.8))):
    a=np.array([run(**kw) for _ in range(12)]); m=a[...,0].min(); good=m>-1e-9 and max(a[...,1].max(),a[...,2].max())<1e-9 if name=='mirror' else m<-1e-2; bad+=not good; print(('ok   ' if good else 'FAIL ')+f"{name:34s} smallest eigenvalue {a[...,0].min():+.1e}; largest imaginary part {a[...,1].max():.1e}; antisymmetric part {a[...,2].max():.1e}",flush=True)
lo=9; dy=9
for _ in range(4000):
    x=r.random(8)**.3; e2=r.random(); A=1/(1-e2*np.outer(x,x))**2; d=np.sqrt(np.diag(A)); lo=min(lo,np.linalg.eigvalsh(A/np.outer(d,d))[0])
    z=x*np.exp(1j*np.pi*r.random(8)); A=1/abs(1-e2*np.outer(z,z))**2; d=np.sqrt(np.diag(A)); dy=min(dy,np.linalg.eigvalsh(A/np.outer(d,d))[0])
c=lo>-1e-9; bad+=not good; print(('ok   ' if good else 'FAIL ')+f"screening factor |U|^2 of 8 densities, 4000 draws, diagonal = 1: smallest eigenvalue static (x real in [0,1)) {lo:+.1e}; dynamic (x complex) {dy:+.3f}")
print("peak MB",round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

raise SystemExit(1 if bad else 0)

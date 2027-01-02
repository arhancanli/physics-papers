#!/usr/bin/env python3
"""Floating point test of Section 8 on the smallest torus with a flux: every cell is replaced by its two lowest states.
Spins 1/2 on (Z/4)^2, 65536 states, energies in units of lambda^2 J_0:
   h(A,d) = sum_b [ -1/2 (e^{iA_b} S+_x S-_y + h.c.) + al S3_x S3_y ] + sum_x d_x S3_x ,   A_b = phase of a PAIR.
al = 0.8266 is the cell of two plaquettes, d_x = (e_+ - e_-)(theta_x)/(lambda^2 J_0) the flux inside a cell; alone such a cell gains |d_x|/2.
The torus has two dimensions here; mirrors, dressing and measurement work there in the same way, but the constant a = 0.0256 belongs to three.
Tests:  (1) the operator inequality in second order:  h - E(0) + sum|d|/2 >= 1/2 [2 Re<f,Lap S-> - <f,Lap f>]  for functions f, fields A, numbers d;
        (2) the price of a field:  E(A,d) - E(0,0) + sum|d|/2 >= 1/2 a M(A), with a number in the place of M(A) that is at least M(A);
        (3) what a detuning of the alternating site energies does to the price.
Controls that must fail: in (1) the phase of the opposite field in the sources, and sources twice as strong; al = 6 in (2) (density wave)."""
import numpy as np, sys, resource, time
import scipy.sparse.linalg as sl
t0=time.time(); L=4; n=L*L; D=1<<n; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 5)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3)
    if m>280: print("STOP memory",m); sys.exit(3)
    return m
st=np.arange(D,dtype=np.int32); bit=np.array([(st>>i)&1 for i in range(n)],dtype=np.int8)     # 1 = spin up
site=lambda x,y:(x%L)+L*(y%L)
bonds=[(site(x,y),site(x+1,y),0,x,y) for x in range(L) for y in range(L)]+[(site(x,y),site(x,y+1),1,x,y) for x in range(L) for y in range(L)]
zz=sum(((bit[a]==bit[b])*.5-.25) for a,b,*_ in bonds).astype(float)
idx=[np.nonzero((bit[a]==0)&(bit[b]==1))[0] for a,b,*_ in bonds]                               # S+_a S-_b acts here
flip=[(1<<a)|(1<<b) for a,b,*_ in bonds]
def flux_field(K,tw=(0,0)):
    """pair phases with the net flux 2 pi K, equal on all squares, and two twists"""
    A=np.zeros(len(bonds))
    for m,(a,b,mu,x,y) in enumerate(bonds):
        if mu==1: A[m]=2*np.pi*K*x/L**2+tw[1]/L
        else: A[m]=(-2*np.pi*K*y/L if x==L-1 else 0)+tw[0]/L
    return A
def lap(A):
    M=np.diag(np.full(n,4.+0j))
    for m,(a,b,*_) in enumerate(bonds): M[a,b]-=np.exp(1j*A[m]); M[b,a]-=np.exp(-1j*A[m])
    return M
def op(A,al,d=None,src=None,sgn=-.5):
    dia=al*zz+(0 if d is None else sum(d[x]*(bit[x]-.5) for x in range(n)))
    def mv(v):
        v=v.ravel(); w=dia*v
        for m in range(len(bonds)):
            i=idx[m]; j=i^flip[m]; z=sgn*np.exp(1j*A[m]); w[j]+=z*v[i]; w[i]+=np.conj(z)*v[j]
        if src is not None:                                                                    # - sum_x (conj(src_x) S-_x + h.c.)
            for x in range(n):
                u=v.reshape(-1,2,1<<x); q=w.reshape(-1,2,1<<x); q[:,0]-=np.conj(src[x])*u[:,1]; q[:,1]-=src[x]*u[:,0]
        return w
    return mv
def E(A,al,**k):
    mv=op(A,al,**k); v0=(rng.standard_normal(D)+.1)+0j
    return sl.eigsh(sl.LinearOperator((D,D),matvec=mv,dtype=complex),k=1,which='SA',tol=1e-7,ncv=18,v0=v0)[0][0]
def Mupper(A):
    """M(A) = min of sum_b |psi_x - e^{iA} psi_y|^2 over unit vectors (duality); every choice is an upper bound"""
    best=99.
    G=4*np.eye(n)-lap(A)
    for s in range(4):
        P=rng.standard_normal((n,n))+1j*rng.standard_normal((n,n)); P/=np.linalg.norm(P,axis=1)[:,None]
        for it in range(3000):
            for x in range(n): q=G[x]@P; P[x]=q/np.linalg.norm(q)
        best=min(best,(4*n-np.einsum('xi,xy,yi->',P.conj(),G,P).real))
    return best
AL=.8266; Z=np.zeros(len(bonds)); a=.0256; E0=E(Z,AL); print("E(0) = %.6f"%E0,flush=True)
bad=0; N=10; low=9.; ctl=0
for t in range(N):
    A=rng.uniform(-np.pi,np.pi,len(bonds)) if t%2 else flux_field(1+t%4,rng.uniform(-3,3,2))+rng.normal(0,.1,len(bonds))
    La=lap(A); v=np.linalg.eigh(La)[1]; f=v[:,0]*4*rng.uniform(.2,.7)+(rng.standard_normal(n)+1j*rng.standard_normal(n))*.1*(t%3)
    d=np.where(rng.random(n)<.3,rng.uniform(-2,2,n),0) if t%4>1 else np.zeros(n)
    r=.5*np.vdot(f,La@f).real; m=(E(A,AL,d=d,src=.5*(La@f))-E0+np.abs(d).sum()/2+r); low=min(low,m); bad+=m<-1e-5
    Lw=lap(-A); ctl+=E(A,AL,src=.5*(Lw@f))+r-E0<-1e-5
print("(1) operator inequality: violated %d of %d, smallest difference of the two sides %.3f"%(bad,N,low))
print("    CONTROL phase of the opposite field in the sources: violated %d of %d"%(ctl,N),flush=True)
La=lap(Z); q=[[],[]]
for p in ((1,0),(1,1),(2,0),(2,1),(2,2)):
    f=.2*np.exp(2j*np.pi*np.array([p[0]*(i%L)+p[1]*(i//L) for i in range(n)])/L); r=.5*np.vdot(f,La@f).real
    for c in (1,2): q[c-1].append(float(round((E(Z,AL,src=.5*c*(La@f))+r-E0)/r,3)))
print("    weak plane waves f, A = 0: (left - right)/(1/2 <f,Lap f>) = %s (0 would be the limit)"%q[0])
print("    CONTROL sources twice as strong: %s %s; time %d s, mem %d MB"%(q[1],"violated" if max(q[1])<0 else "not violated",time.time()-t0,mem()),flush=True)
Ms={K:Mupper(flux_field(K)) for K in (1,2,4)}
for al in (0.,AL,1.,6.):
    e0=E(Z,al); r=[(K,float(round(E(flux_field(K),al)-e0,4)),float(round(Ms[K],2)),float(round((E(flux_field(K),al)-e0)/(.5*Ms[K]),4))) for K in Ms]
    print("(2) al = %.4f: (flux in h/2e, E(A)-E(0), M, ratio to M/2) %s  %s"%(al,r,"all above a" if min(x[3] for x in r)>a else "CONTROL below a"),flush=True)
mn=9
for t in range(8):
    A=flux_field(2,rng.uniform(-3,3,2))+rng.normal(0,.3,len(bonds)); d=np.zeros(n); i=rng.choice(n,1+t,replace=False); d[i]=rng.uniform(-3,3,1+t)
    mn=min(mn,(E(A,AL,d=d)-E0+np.abs(d).sum()/2)/(.5*Mupper(A)))
print("    flux h/e, irregular field, and fluxes inside 1 to 8 cells: smallest ratio %.4f"%mn,flush=True)
sg=np.array([(-1.)**(i%L+i//L) for i in range(n)])
print("(3) detuning s (-1)^x S3_x, flux h/e: (s, E(A)-E(0) at the same s, ratio) %s"%[(s,float(round(x,5)),float(round(x/(.5*Ms[2]),5))) for s in (0,.5,1,2,4,8) for x in [E(flux_field(2),AL,d=s*sg)-E(Z,AL,d=s*sg)]])
print("time %d s, peak MB %d"%(time.time()-t0,mem()))

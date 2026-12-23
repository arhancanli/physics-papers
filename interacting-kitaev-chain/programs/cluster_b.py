# Program B for the cluster certificate, written separately from cluster_a.cpp.  usage: cluster_b.py N g,lam,m1[,m2...] ...
# Subsets s of {0..N-1} of fixed parity are stored by their first N-1 bits, as a tensor with N-1 axes; H acts by flipping axes.
# Floating point only proposes vectors.  The checks use Python integers of any length (vectors in units 2^-100, energies in units 2^-80/D):
#   v > 0 on the even sector:  E_lo = min (Hv/v) <= E_0 <= max (Hv/v) = E_up                                   (Collatz, Wielandt)
#   o > 0 with (H-E_up) o >= v off the empty set, o(empty)=0:   |psi - v| <= (E_up-E_lo) o,  psi(empty)=v(empty)=1
#   X > 0 with (H-E_up-+m) X >= B (v + (E_up-E_lo) o):          X >= (H-E_0-+m)^{-1} B psi
import sys, time
from fractions import Fraction as Fr
import numpy as np, scipy.sparse.linalg as sla
D=200; PV=100; PE=80
class Cluster:
    def __init__(c,N,G,L):
        c.N,c.G,c.L,n=N,G,L,N-1; c.shape=(2,)*n; k=np.arange(1<<n); pc=sum((k>>i)&1 for i in range(n)).reshape(c.shape)
        c.diag=[-D*(N-2*(pc+((pc+p)&1))) for p in (0,1)]                      # parity p fixes whether site N-1 belongs to s
        ax=lambda *a: tuple(a_ for a_ in a if a_<n)
        c.nn=[ax(i,i+1) for i in range(N-1)] if G else []; c.nnn=[ax(i,i+2) for i in range(N-2)] if L else []
    def H(c,p,v):
        r=c.diag[p]*v
        for J,fl in ((c.G,c.nn),(c.L,c.nnn)):
            if fl:
                t=np.flip(v,fl[0]).copy()
                for a in fl[1:]: t+=np.flip(v,a)
                r=r-J*t
        return r
    def spin(c,i,v): return np.flip(v,i) if i<c.N-1 else v                    # s_i changes the parity; for i=N-1 the first N-1 bits stay
    def B(c,v): return (c.G+c.L)*(c.spin(0,v)+c.spin(c.N-1,v))+c.L*(c.spin(1,v)+c.spin(c.N-2,v))
    def solve(c,p,E,b,drop=False):                                            # (H-E) x = b by conjugate gradients, diagonal preconditioner
        keep=np.ones(c.shape); 
        if drop: keep[(0,)*(c.N-1)]=0
        pre=1/np.maximum(c.diag[p]-E,.05*D); x=np.zeros(c.shape); r=b*keep; z=pre*r; d=z.copy(); rz=(r*z).sum(); r0=np.abs(r).max()
        for _ in range(4000):
            q=(c.H(p,d)-E*d)*keep; dq=(d*q).sum()
            if not dq>0: return None
            a=rz/dq; x+=a*d; r-=a*q
            if np.abs(r).max()<1e-14*r0: break
            z=pre*r; n=(r*z).sum(); d=z+n/rz*d; rz=n
        return x
big=lambda v: np.array([int(t) for t in np.ldexp(v,PV).ravel()],dtype=object).reshape(v.shape)
def ceil_div(a,b): return -((-a)//b)
def run(N,g,l,ms):
    G,L=(int(Fr(x)*D) for x in (g,l)); assert Fr(g)*D==G and Fr(l)*D==L; c=Cluster(N,G,L); e0=(0,)*(N-1); n=1<<(N-1)
    op=sla.LinearOperator((n,n),matvec=lambda v:c.H(0,v.reshape(c.shape)).ravel(),dtype=float)
    w,v=sla.eigsh(op,k=1,which='SA',v0=np.ones(n),tol=1e-13); E=w[0]; v=np.abs(v[:,0]).reshape(c.shape)
    for _ in range(400):                                                      # sweeps with positive terms: small components get a small relative error
        v=(c.diag[0]*v-c.H(0,v))/(c.diag[0]-E); v/=v[e0]
    v=np.maximum(v,1e-290); Vb=big(v); Vb[e0]=1<<PV; assert min(Vb.flat)>0
    HV=c.H(0,Vb); q=HV*(1<<PE); Elo=min((q//Vb).flat); Eup=max(ceil_div(q,Vb).flat); wd=Eup-Elo                      # exact enclosure of E_0
    o=c.solve(0,E,v+1e-8,True)
    if o is None: return [(m,None,'the even trial vector is not good enough') for m in ms],None
    ob=big(np.maximum(o,0)); ob[e0]=0; t=(c.H(0,ob)<<PE)-Eup*ob-(Vb<<PE); t[e0]=0
    if min(t.flat)<0: return [(m,None,'the barrier fails') for m in ms],None
    er=ceil_div(wd*ob,1<<PE); up=Vb+er; dn=np.maximum(Vb-er,0); up[e0]=dn[e0]=1<<PV; den=(dn*dn).sum(); b=c.B(up); bf=np.ldexp(b.astype(float),-PV); out=[]
    for m in ms:
        M=int(Fr(m)*D); assert Fr(m)*D==M; tot=0; why=None
        for sg in (1,-1):
            x=c.solve(1,E+sg*M,bf+1e-7)
            if x is None or x.min()<=0: why='no positive solution in the odd sector: m is above the gap of the cluster'; break
            X=big(x); t=(c.H(1,X)<<PE)-(Eup+sg*M*(1<<PE))*X-(b<<PE)
            if min(t.flat)<0 or min(X.flat)<=0: why='an exact check failed'; break
            tot+=(c.spin(N//2,up)*X).sum()                                    # flips the centre: even sector -> odd sector
        out.append((m,None if why else Fr(int(tot),int(den)),why))
    return out,float(Fr(int(wd),D<<PE))
if __name__=='__main__':
    t0=time.time(); N=int(sys.argv[1]); good=rows=0
    for a in sys.argv[2:]:
        g,l,*ms=a.split(','); out,w=run(N,g,l,ms)
        for m,f,why in out:
            rows+=1; cert=f is not None and f<1; good+=cert
            print('N=%d g=%.3f lam=%.3f m=%.3f phi <= %s %s'%(N,float(g),float(l),float(m),'nan' if f is None else '%.6f'%(ceil_div(f.numerator*10**6,f.denominator)/1e6),'CERTIFIED' if cert else 'REFUSED, '+(why or 'phi is not below 1'))+('  (width of the energy interval %.0e, %.0f s)'%(w,time.time()-t0) if w is not None else ''),flush=True)
    print('RESULT cluster_b %d of %d certified %s'%(good,rows,'OK' if good==rows else 'FAIL')); sys.exit(good!=rows)

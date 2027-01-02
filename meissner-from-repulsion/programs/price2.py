# Own exact diagonalisation (FLOATING POINT), written from the statement: two cells, each ONE plaquette with U = 2, one bond between them.
# Letters a as in the text: the odd cell has the hopping and the site energies with the opposite sign. Phases theta in the rings, A(j) on the four links.
# The state is a matrix (spin up) x (spin down), so H psi = h_up psi + psi h_dn^T + D*psi.  All sectors of 5 to 11 electrons are admitted.
# (a) mirror inequality E(A;x,y) >= (E_u(x)+E_u(y))/2 for random phases; control: crystal without the sign product -1 on mixed faces.
# (b) formula (6.1): J_0, Delta and c_1 from the levels of two cells, against the values of one ring.
# (c) the dangerous term: a field between the cells drives a current in at some sites and out at others; the mixed derivative with the ring flux is not 0,
#     and still the price of every field stays above G(x)+G(y) - eta (x^2+y^2), with eta -> 0 as lambda -> 0. Control: the same with the bound G replaced by 0.
import sys,math,itertools,resource,numpy as np
from scipy.sparse.linalg import eigsh,LinearOperator
pop=lambda x:bin(x).count('1')
def second(h,k):                                               # second quantisation of an n x n matrix on k particles
    n=len(h); st=[m for m in range(1<<n) if pop(m)==k]; ix={m:i for i,m in enumerate(st)}; M=np.zeros((len(st),)*2,complex)
    for c,m in enumerate(st):
        for p in range(n):
            if m>>p&1:
                for r in range(n):
                    if h[r,p]==0: continue
                    m1=m^(1<<p)
                    if m1>>r&1: continue
                    M[ix[m1|1<<r],c]+=h[r,p]*(-1)**(pop(m&((1<<p)-1))+pop(m1&((1<<r)-1)))
    return M,np.array([[m>>j&1 for j in range(n)] for m in st],float)
U=2.
def ring(al,s): 
    h=np.zeros((4,4),complex)
    for j in range(4): h[j,(j+1)%4]+=-s*np.exp(1j*al/4); h[(j+1)%4,j]+=-s*np.exp(-1j*al/4)
    return h
def dense(al,N):                                               # lowest level of one ring with N electrons (U n n - U/2 n + U)
    u,d=(N+1)//2,N//2; A,na=second(ring(al,1),u); B,nb=second(ring(al,1),d)
    H=np.kron(A,np.eye(len(B)))+np.kron(np.eye(len(A)),B)+np.diag((U*(na@nb.T)).ravel()-U*N/2+U); return np.linalg.eigvalsh(H)
E4=dense(0,4)[0]; E2=dense(0,2)[0]; nu=(E2-E4)/2
def G(al): return min(0.,min(dense(al,N)[0]+nu*(N-4)-E4 for N in range(0,9)))
def E(lam,A,x,y,mu=0.,sect=(6,7,8,9,10),k=1,tol=1e-10):
    h=np.zeros((8,8),complex); h[:4,:4]=ring(x,1); h[4:,4:]=ring(y,-1)
    for j in range(4): h[j,4+j]=-lam*np.exp(1j*A[j]); h[4+j,j]=np.conj(h[j,4+j])
    h+=np.diag([nu+mu]*4+[-nu-mu]*4); o=[]
    for N in sect:
        u,d=(N+1)//2,N//2; HA,na=second(h,u); HB,nb=second(h,d); D=U*(na@nb.T)-U*N/2+2*U-2*E4; n=(len(HA),len(HB)); HBT=HB.T
        f=lambda v:(lambda P:(HA@P+P@HBT+D*P).ravel())(v.reshape(n))
        v0=np.random.default_rng(1).normal(size=n[0]*n[1])+0j
        w=eigsh(LinearOperator((n[0]*n[1],)*2,matvec=f,dtype=complex),k=k,which='SA',ncv=40 if k==1 else 60,tol=tol,v0=v0,return_eigenvectors=False); o.append(sorted(w))
    return min(x[0] for x in o) if k==1 else o
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1<<20)
w=sys.argv[1]; rng=np.random.default_rng(3); z=np.zeros(4)
if w=='a':
    m=[]
    for k in range(6):
        lam=(.3,.05)[k%2]; s=(3.,.1,1.)[k%3]; A=rng.uniform(-s,s,4); x,y=rng.uniform(-s,s,2)
        m.append(E(lam,A,x,y)-(E(lam,z,x,x)+E(lam,z,y,y))/2)
    print('(a) margins of the mirror inequality (must be >= 0):',' '.join('%.5f'%t for t in m),'violated',sum(t<-1e-8 for t in m),'of',len(m))
    K=np.array([0,math.pi,0,math.pi]); print('    CONTROL crystal with flux 0 on the mixed faces: energy of the field pi minus energy of no field %.5f (negative: a field lowers the energy)'%(E(.3,z,0,0)-E(.3,K,0,0)))
if w=='b':
    r=[]
    for lam in (.003,.0015):
        o=E(lam,z,0,0,0.,(6,8),2,1e-12); e6=o[0][0]; a,b=o[1]; c=(a+b)/2     # at mu: levels c -+ sqrt((lam^2 J/2)^2+(2 mu - c1 lam^2)^2)
        p=E(lam,z,0,0,lam**2*30,(8,),2,1e-12)[0]; s0=((b-a)/2/lam**2)**2; s1=((p[1]-p[0])/2/lam**2)**2   # s(m)=J^2/4+(2m-c1)^2, m = mu/lam^2
        c1=(4*900-(s1-s0))/(4*30); J=2*math.sqrt(s0-c1**2); r.append((J,(e6-c)/lam**2*2/J,c1)); print('    lambda',lam,'J_0 %.4f Delta %.5f c_1 %.4f'%r[-1])
    e=[(4*q-p)/3 for p,q in zip(*r)]; print('(b) extrapolated J_0 %.3f Delta %.5f c_1 %.3f; one ring: 100.485, 1.22076'%tuple(e))
if w=='c':
    v=np.array([1.,-1.,0.,0.]) if len(sys.argv)<3 else np.array(eval(sys.argv[2]))
    for lam in (.02,.005,.0025):
        mu=0.; e0=E(lam,z,0,0,mu); hh=.1
        for x,y in ((.03,0.),(.03,-.03),(.08,-.08)):
            best=min(((E(lam,g*v,x,y,mu)-e0),g) for g in (-.4,-.1,-.02,0.,.02,.1,.4)); q=x*x+y*y
            print(f'    lambda {lam} fluxes {x} {y}: lowest E-E(0) {best[0]:+.3e} at A = {best[1]} v; G+G = {G(x)+G(y):+.3e}; eta needed {max(0,(G(x)+G(y)-best[0])/q):.4f}; bound 0 instead of G: {"violated" if best[0]<-1e-10 else "holds"}')
        mixed=(E(lam,hh*v,hh,0,mu,(8,),1,1e-13)-E(lam,-hh*v,hh,0,mu,(8,),1,1e-13))/(2*hh*hh)
        same=(E(lam,hh*v,hh,hh,mu,(8,),1,1e-13)-E(lam,-hh*v,hh,hh,mu,(8,),1,1e-13))/(2*hh*hh)
        print(f'    lambda {lam}: mixed derivative E_(A,flux)/lambda^2: flux in one cell {mixed/lam**2:+.5f}, same flux in both {same/lam**2:+.5f} (must be 0 by the mirror inequality)',flush=True)
print('peak MB %.0f'%mem())

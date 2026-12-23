# constant_d2_better.py: better constant for d=2, S=1/2 (Section 12.2). Eigenvectors are found in floating point, rounded to INTEGERS; the two bounds are then evaluated in integer arithmetic.
# (a) e_0 >= energy of a product of 4x4 clusters (Rayleigh quotient). (b) e_H <= Collatz-Wielandt bound for weighted 4x4 clusters. (c) m_2^+ from monotone upper sums.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from fractions import Fraction as Fr
n=16;N=1<<n; idx=np.arange(N)
bonds=[(i*4+j,i*4+j+1) for i in range(4) for j in range(3)]+[(i*4+j,i*4+j+4) for i in range(3) for j in range(4)]
bit=lambda x:(idx>>x)&1
def hopm(x,y):
    m=bit(x)!=bit(y); r=idx[m]; return sp.csr_matrix((np.ones(len(r),dtype=np.int64),(r^(1<<x)^(1<<y),r)),shape=(N,N))
H=sum(hopm(x,y) for x,y in bonds); flip=[idx^(1<<x) for x in range(n)]
cross=[(i*4+3,i*4) for i in range(4)]+[(12+j,j) for j in range(4)]
m=np.full(n,.45); psi=None
for it in range(12):
    f=np.zeros(n)
    for x,y in cross: f[x]+=2*m[y]; f[y]+=2*m[x]
    fl=[x for x in range(n) if f[x]]
    def mv(v): v=v.ravel(); return -(H@v)-sum(.5*f[x]*v[flip[x]] for x in fl)
    psi=sla.eigsh(sla.LinearOperator((N,N),matvec=mv,dtype=float),k=1,which='SA',v0=psi,tol=1e-6)[1][:,0]; m=np.array([.5*psi@psi[flip[x]] for x in range(n)])
z=np.rint(psi*2**26).astype(np.int64); isum=lambda a:int(np.add.reduce(a.astype(object))) 
def dot(a,b): return sum(int(np.dot(a[i:i+64],b[i:i+64])) for i in range(0,N,64))   # each block < 2^63
nn=dot(z,z); hh=dot(z,(H@z)); mm=[Fr(dot(z,z[flip[x]]),2*nn) for x in range(n)]
e0=(Fr(hh,nn)+sum(2*mm[x]*mm[y] for x,y in cross))/32
print('(a) e_0 >=',float(e0)-1e-12)
sec=idx[np.array([bin(i).count('1')==8 for i in range(N)])]; M=len(sec); P=sp.csr_matrix((np.ones(M,dtype=np.int64),(np.arange(M),sec)),shape=(M,N))
edge=lambda x:(x//4 in(0,3))or(x%4 in(0,3)); corner=lambda x:x in(0,3,12,15)
w=lambda x,y: 55 if corner(x) or corner(y) else (85 if edge(x) and edge(y) else (1000 if not edge(x) and not edge(y) else 517))
# B = -4 sum w S.S after the sublattice rotation: off-diagonal 2w >= 0, diagonal -w(+-1); integer matrix. Largest eigenvalue over all sectors is the singlet one (S_tot=0 for equal sublattices, any positive weights: Lieb-Mattis)
B=sum(2*w(x,y)*(P@hopm(x,y)@P.T)-w(x,y)*sp.diags(((2*bit(x)-1)*(2*bit(y)-1))[sec].astype(np.int64)) for x,y in bonds).tocsr().astype(np.int64)
lam,v=sla.eigsh(B.astype(float),k=1,which='LA',tol=1e-13); v=np.abs(v[:,0]); shift=30000
for _ in range(400): v=B@v+shift*v; v/=v.max()
v=np.maximum(np.rint(v*2**40),1).astype(np.int64); Bv=B@v; r=Bv/v; W=sum(w(x,y) for x,y in bonds)
eH=2*r.max()/4/W*(1+1e-12); print('(b) e_H <=',eH,'Rayleigh value',2*lam[0]/4/W,'smallest component',v.min())
def msum(beta,e,c2,nq=6000):   # upper sum of (1-bE)^+ sqrt(e+c2 C) (1/sqrt E): with c2<=e, decreasing in E
    h=np.pi/nq; s=4*np.sin(np.arange(nq)*h/2)**2*(1-1e-13); tot=0
    for i in range(nq):
        E=s[i]+s; E=E[1:] if i==0 else E; E=E[E<1/beta]
        if len(E)==0: break
        tot+=((1-beta*E)*np.sqrt(np.maximum((e+c2*(1-E/4))/E,0))).sum()
    J=(tot*h*h+np.sqrt(e+c2)*(np.pi/2)*2*h*np.log(1+np.sqrt(2)))/np.pi**2*(1+1e-9); return .5-2*beta*(1-e)-J
lo=float(e0)-1e-9; hi=np.sqrt(6)/4; g=np.linspace(lo,hi,9); best=(-9,)
for b in (.14,.16,.18,.2,.22):
    # between grid points: m >= value with e at the lower end in the linear term, cost with e and c2 at their largest values in the cell
    v=min(msum(b,g[i+1],min(g[i+1],2*(eH-g[i])),1500)-2*b*(g[i+1]-g[i]) for i in range(8)); best=max(best,(v,b))
b=best[1]; g=np.linspace(lo,hi,41); vals=[msum(b,g[i+1],min(g[i+1],2*(eH-g[i])),4000)-2*b*(g[i+1]-g[i]) for i in range(40)]
print('(c) beta',b,'m_2^+ >=',min(vals)-1e-9,'worst cell',int(np.argmin(vals))); assert min(vals)-1e-9>=.0565
print('RESULT m_2>=.0565 True')

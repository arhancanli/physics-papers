"""Program B1.  N two-level atoms with a hole, exactly: one cavity mode, two outside modes, thermal atoms, a non-Gaussian start with one photon outside.
Schroedinger dynamics in the sectors of the total spin against the limit (atoms replaced by one thermal oscillator).  Prints the trace distance of ALL light.
usage: b1_finite_atoms.py NC NO N1,N2,...   (truncation of the cavity mode, of the outside modes, numbers of atoms)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import time
import numpy as np, scipy.sparse as sp
from math import comb,exp,cosh,tanh,sqrt
w,E,g,beta=1.0,1.3,0.9,1.2; nu=np.array([0.7,1.5]); kap=np.array([0.55,0.6])
nc,no=int(sys.argv[1]),int(sys.argv[2]); Ns=[int(s) for s in sys.argv[3].split(',')]
def a(n): return sp.diags(np.sqrt(np.arange(1,n)),1,format='csr')
I=lambda n: sp.identity(n,format='csr')
def kr(*x):
    r=x[0]
    for y in x[1:]: r=sp.kron(r,y,format='csr')
    return r
dl=nc*no*no
ac=kr(a(nc),I(no),I(no)); b=[kr(I(nc),a(no),I(no)),kr(I(nc),I(no),a(no))]
x=(ac+ac.T)/sqrt(2*w); phi=sqrt(w)*x
def sq(op,n): return op@op
a1=a(nc+2); X2=((a1+a1.T)@(a1+a1.T))[:nc,:nc]/(2*w)       # x^2 without truncation error at the edge
HL=w*ac.T@ac + sum(nu[i]*b[i].T@b[i]+kap[i]*sqrt(nu[i]/2)*x@(b[i]+b[i].T) for i in (0,1)) + 0.5*(kap**2).sum()*kr(X2,I(no),I(no))
def evolve(H,V,ts):      # Taylor steps, V = matrix of columns
    nrm=abs(H).sum(1).max(); out=[]; t=0
    for T in ts:
        n=max(1,int(np.ceil((T-t)*nrm/4))); dt=(T-t)/n
        for _ in range(n):
            term=V.copy(); 
            for k in range(1,60):
                term=(-1j*dt/k)*(H@term); V=V+term
                if np.abs(term).max()<1e-13: break
        t=T; out.append(V)
    return out
ts=[1.0,2.0,4.0,7.0]
rng=np.random.default_rng(5)
def start():             # cavity (|0>+|2>)/sqrt2 , outside: one photon in mode 0 (non-Gaussian)
    c=np.zeros(nc,complex); c[0]=c[2]=1/sqrt(2); o0=np.zeros(no); o0[1]=1; o1=np.zeros(no); o1[0]=1
    return np.kron(np.kron(c,o0),o1)
psi=start()
def reduced(H,D,vecs,ps):       # light x matter(D); initial matter basis states
    rho=[np.zeros((dl,dl),complex) for _ in ts]
    for i0 in range(0,len(vecs),8):
        V=np.zeros((dl*D,len(vecs[i0:i0+8])),complex)
        for c,m in enumerate(vecs[i0:i0+8]): V[np.arange(dl)*D+m,c]=psi
        for k,W in enumerate(evolve(H,V,ts)):
            for c in range(W.shape[1]):
                M=W[:,c].reshape(dl,D); rho[k]+=ps[i0+c]*(M@M.conj().T)
    return rho
t0=time.time()
D=26; q=exp(-beta*E); A=a(D); a2=a(D+2); B1=g*sqrt(tanh(beta*E/2)); B2=((a2+a2.T)@(a2+a2.T))[:D,:D]*B1**2
Hinf=kr(HL,I(D))+kr(I(dl),E*A.T@A)+kr(phi,B1*(A+A.T))+kr(I(dl),B2)/(2*w)
nm=14; ps=(1-q)*q**np.arange(nm); lim=reduced(Hinf,D,list(range(nm)),ps)
print('limit: weight kept %.6f, trace %s, edge population cavity %.1e outside %.1e'%(ps.sum(),['%.6f'%r.trace().real for r in lim],max(np.diag(r).real.reshape(nc,no,no)[-2:].sum() for r in lim),max(np.diag(r).real.reshape(nc,no,no)[:,-1:].sum() for r in lim)),flush=True)
nout=np.diag((b[0].T@b[0]+b[1].T@b[1]).toarray())
chi=2*g*g*tanh(beta*E/2)/(E*w); print('chi %.2f chi_h %.2f'%(chi,(kap**2).sum()/w**2))
for N in Ns:
    guard.mem(); rho=[np.zeros((dl,dl),complex) for _ in ts]; tot=0
    Z=(2*cosh(beta*E/2))**N; J=N/2
    while J>=0:
        k=int(round(N/2-J)); mult=comb(N,k)-(comb(N,k-1) if k>0 else 0); d=int(2*J+1); m=J-np.arange(d)
        p=mult*np.exp(-beta*E*m)/Z; keep=[i for i in range(d) if p[i]>1e-6]
        if keep:
            Jp=np.sqrt(np.maximum(J*(J+1)-m[1:]*(m[1:]+1),0)); Jx=sp.diags([Jp/2,Jp/2],[1,-1],shape=(d,d),format='csr') if d>1 else sp.csr_matrix((1,1))
            P=2*g/sqrt(N)*Jx; H=kr(HL,I(d))+kr(I(dl),E*sp.diags(m,format='csr'))+kr(phi,P)+kr(I(dl),P@P)/(2*w)
            r=reduced(H,d,keep,p[keep]); tot+=p[keep].sum()
            for i in range(len(ts)): rho[i]+=r[i]
        J-=1
    dist=[np.abs(np.linalg.eigvalsh(rho[i]/tot-lim[i]/ps.sum())).sum() for i in range(len(ts))]
    dn=[(np.diag(rho[i]).real@nout)/tot-(np.diag(lim[i]).real@nout)/ps.sum() for i in range(len(ts))]
    print('N %3d weight %.5f | trace distance at t=1,2,4,7: %s | N x dist: %s | outside photons diff x N: %s | %.0f s'%(N,tot,' '.join('%.4f'%z for z in dist),' '.join('%.2f'%(N*z) for z in dist),' '.join('%.2f'%(N*z) for z in dn),time.time()-t0),flush=True)
print('outside photons in the limit',['%.3f'%((np.diag(r).real@nout)/ps.sum()) for r in lim])
print('RESULT done')

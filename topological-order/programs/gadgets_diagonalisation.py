# The mediator gadgets of Section 8 by exact diagonalisation at finite lambda; shares no code with gadgets_series.py.
import numpy as np, itertools
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
g=True
def ok(n,c):
    global g; g&=bool(c); print(('PASS ' if c else 'FAIL ')+n)
# qubit Hamiltonian from list (coef, xmask, zmask), operator X^x Z^z (no Y pairs on one site unless sign handled by the caller)
def dense(terms,n):
    N=1<<n; H=np.zeros((N,N)); s=np.arange(N)
    for c,x,z in terms:
        par=np.array([bin(v).count('1')&1 for v in s&z]); H[s^x,s]+=c*(1-2*par)
    return H
b=lambda *q: sum(1<<i for i in q)
# ---- E1 crossed mediators, sites 0,1, mediators 2,3: low levels against lambda^4(20+8XX+4YY+8ZZ) + lambda^4 target
def yy(l,cross=True,V2=1.0,fix=8.0,t=(0,0,0)):
    T=[(1.0,0,0),(-.5,0,b(2)),(-.5,0,b(3))]
    B=3 if cross else 2
    T+=[(l,b(2,0),0),(l,b(2,1),0),(l,b(B),b(0)),(l,b(B),b(1))]
    T+=[(V2*2*l**2+l**4*(t[0]-fix),b(0,1),0),(V2*2*l**2+l**4*(t[2]-fix),0,b(0,1))]
    return T
def lev(tx,ty,tz): return np.sort([tx*a+ty*(-a*c)+tz*c for a in (1,-1) for c in (1,-1)])   # YY=-(XX)(ZZ)
def dev(l,**k):
    E=np.linalg.eigvalsh(dense(yy(l,**k),4))[:4]/l**4; E-=E.mean(); return np.abs(E-lev(.7,4,-1.3)).max()
r=[dev(l,t=(.7,0,-1.3)) for l in (.05,.025,.0125)]; ok('E1 YY by crossed mediators: deviation of (E-mean)/lambda^4 from 0.7XX+4YY-1.3ZZ: %.3f %.3f %.3f (factor 4 per halving)'%tuple(r),r[2]<.05 and r[0]/r[1]>3 and r[1]/r[2]>3)
r=[dev(l,cross=False,t=(.7,0,-1.3)) for l in (.05,.025,.0125)]; ok('E1 control one mediator: %.1f %.1f %.1f does not converge'%tuple(r),r[2]>1)
r=[dev(l,fix=0.,t=(.7,0,-1.3)) for l in (.05,.025,.0125)]; ok('E1 control without the fourth-order correction: %.2f %.2f %.2f'%tuple(r),r[2]>1)
# ---- E2 four sign-averaged mediators for the string X0 Z1 X2 (fourth letter 1): sites 0,1,2, mediators 3..6
def avg(l,eps):
    T=[]
    for i,(p,q,s) in enumerate(eps): T+=[(.5,0,0),(-.5,0,b(3+i)),(p*l,b(3+i,0),0),(q*l,b(3+i),b(1)),(s*l,b(3+i,2),0),(p*q*s*l,b(3+i),0)]
    return T
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]        # sign of letter 4 = product: +1; global sign removed
def split(l,eps):
    E=np.linalg.eigvalsh(dense(avg(l,eps),3+len(eps)))[:8]/l**4; return E[4:].mean()-E[:4].mean(),max(np.ptp(E[:4]),np.ptp(E[4:]))
r=[split(l,eps) for l in (.025,.0125,.00625)]; ok('E2 X0Z1X2 by 4 mediators: splitting/lambda^4 = %.2f %.2f %.2f -> 192, spread inside the two quartets %.1e'%(*[a for a,_ in r],max(c for _,c in r)),abs(r[2][0]-192)<1 and abs(r[2][0]-192)<abs(r[1][0]-192)/3 and max(c for _,c in r)<1e-3)
r=[split(l,eps[:3]) for l in (.025,.0125,.00625)]; ok('E2 control 3 mediators: spread inside the quartets grows: %.0f %.0f %.0f'%tuple(c for _,c in r),r[2][1]>1000)
# ---- E3 Heisenberg magnet of 16 spins 1/2 (tetrahedra i,j,a,b) for the whole crossed-mediator Hamiltonian at lambda_2
st=np.array([s for s in range(1<<16) if bin(s).count('1')==8]); pos=-np.ones(1<<16,dtype=int); pos[st]=np.arange(len(st))
def heis(J):
    R=[];C=[];V=[];D=np.zeros(len(st))
    for (p,q),c in J.items():
        if c==0: continue
        d=((st>>p)^(st>>q))&1; D+=c*(.25-.5*d); k=np.nonzero(d)[0]; R.append(pos[st[k]^((1<<p)|(1<<q))]); C.append(k); V.append(np.full(len(k),c/2))
    n=np.arange(len(st)); return coo_matrix((np.concatenate(V+[D]),(np.concatenate(R+[n]),np.concatenate(C+[n]))),shape=(len(st),)*2).tocsr()
u=np.array([[0,1],[3**.5/2,-.5],[-3**.5/2,-.5]]); e=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def magnet(M,F,l,wrong=None):      # pseudospin H = sum M[t,u] (2x2 over X,Z) + F[t].(X,Z)
    J={}; fld={t:np.array(F.get(t,(0,0)),float) for t in range(4)}
    for (t,s),m in M.items():
        c=-6*(4/9)*u@np.array(m,float)@u.T; c-=c.min(); 
        if wrong=='unbalanced': c[0,0]+=1.                    # row sums no longer equal: a field appears
        K=e.T@np.sqrt(c)@e; K-=K.min()
        if wrong=='bond': K=K[[1,2,0,3]]                      # corners of the first tetrahedron permuted
        for i in range(4):
            for j in range(4): J[(4*t+i,4*s+j)]=l*K[i,j]
    for t in range(4):
        a=2/3*u@fld[t]                                        # sum_p a_p u_p = field ; P S.S P = -1/4+u_p.s/2
        for p in range(3): J[(4*t+pairs[p][0][0],4*t+pairs[p][0][1])]=1+2*l*l*a[p]; J[(4*t+pairs[p][1][0],4*t+pairs[p][1][1])]=1.
    return J
def pseudo(M,F):
    T=[]
    for (t,s),m in M.items(): T+=[(m[0][0],b(t,s),0),(m[0][1],b(t),b(s)),(m[1][0],b(s),b(t)),(m[1][1],0,b(t,s))]
    for t,f in F.items(): T+=[(f[0],b(t),0),(f[1],0,b(t))]
    return np.linalg.eigvalsh(dense(T,4))
l2=.5; w=2*l2**2-8*l2**4
M={(2,0):((l2,0),(0,0)),(2,1):((l2,0),(0,0)),(3,0):((0,l2),(0,0)),(3,1):((0,l2),(0,0)),(0,1):((w+.7*l2**4,0),(0,w-1.3*l2**4))}; F={2:(0,-.5),3:(0,-.5)}
ref=pseudo(M,F); ref=ref-ref.mean()
def d3(l,wrong=None):
    J=magnet(M,F,l,wrong); E=np.sort(eigsh(heis(J),k=16,which='SA',tol=1e-13,ncv=90,maxiter=20000)[0])/l**2; return np.abs(E-E.mean()-ref).max(),min(J.values()),sum(v>0 for v in J.values())
ls=(.02,.01,.005); r=[d3(l) for l in ls]; ok('E3 16 spins, %d bonds, smallest J %.3f >= 0: sixteen low levels against the XZ pseudospin Hamiltonian, deviation of E/lambda^2: %.3f %.3f %.3f (levels spread over %.2f)'%(r[0][2],min(x[1] for x in r),*[x[0] for x in r],np.ptp(ref)),min(x[1] for x in r)>=0 and r[2][0]<.6*r[1][0]<.4*r[0][0] )
for wr in ('unbalanced','bond'):
    r=[d3(l,wr)[0] for l in ls[1:]]; ok('E3 control, wrong %s: %.2f %.2f does not converge'%(wr,*r),r[1]>.3)
print('RESULT','ALL PASS' if g else 'FAILURE')

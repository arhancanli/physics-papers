"""Test 5c: levels of the block of the main example in floating point, norm of a hopping term, and two such blocks at 10, 11, 12 electrons.
RESULT ok only if the numbers needed in Proposition 10.6 and the pair binding (2.10) hold with W=8 lambda (two bonds)."""
import numpy as np, math, resource, sys
import functools
print=functools.partial(print,flush=True)
from itertools import combinations
from scipy.sparse.linalg import eigsh, LinearOperator
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>580: print("STOP memory",m); sys.exit(1)
    return m
T=np.zeros((5,5)); 
for x,y,v in [(0,1,1),(0,3,1),(1,3,.365),(0,2,-1),(0,4,-1),(2,4,-.365)]: T[x,y]=T[y,x]=v
U=1.2; om=np.array([1,.5,.5,.5,.5])
def secq(h,n):
    M=h.shape[0]; st=[sum(1<<i for i in c) for c in combinations(range(M),n)]; ix={s:i for i,s in enumerate(st)}
    A=np.zeros((len(st),)*2,h.dtype)
    for i,s in enumerate(st):
        for q in range(M):
            if not s>>q&1: continue
            s1=s^(1<<q); g1=bin(s&((1<<q)-1)).count("1")
            for p in range(M):
                if h[p,q]==0 or s1>>p&1: continue
                A[ix[s1|(1<<p)],i]+=h[p,q]*(-1)**(g1+bin(s1&((1<<p)-1)).count("1"))
    return A,np.array([[s>>x&1 for x in range(M)] for s in st],float)
S=[secq(-T,n) for n in range(6)]; lev={n:[] for n in range(11)}
for a in range(6):
    for b in range(6):
        A,oa=S[a]; B,ob=S[b]; d=U*(oa-.5)@(ob-.5).T
        H=np.kron(A,np.eye(len(B)))+np.kron(np.eye(len(A)),B)+np.diag(d.ravel()); lev[a+b]+=list(np.linalg.eigvalsh(H))
e0=min(min(v) for v in lev.values()); lev={n:np.sort(np.array(v)-e0) for n,v in lev.items()}
print("7 e(n), n=0..10:"," ".join(f"{lev[n][0]:.6f}" for n in range(11)))
print("  second level n=4: %.6f, n=6: %.6f ; all levels sorted: %s"%(lev[4][1],lev[6][1],np.round(np.sort(np.concatenate(list(lev.values())))[:5],6)))
G=min(lev[n][0] for n in (1,3,5,7,9)); c=(1+math.sqrt(8))/2
print(f"  Gamma(odd)={G:.6f}; local pair binding e(n)-(e(n-1)+e(n+1))/2:"," ".join(f"n={n}:{lev[n][0]-(lev[n-1][0]+lev[n+1][0])/2:+.4f}" for n in (1,3,5,7,9)))
print(f"  needed at half filling for all 2W<Gamma: e(3)={lev[3][0]:.4f} >= {G*(1+c/2):.4f}, e(1)={lev[1][0]:.4f} >= {G*(1+1.5*c):.4f}")
for m in (6,7,8,9,10): d=lev[m]-lev[m-2][:len(lev[m])]; print(f"  level order m={m}->{m-2}: min_i(eps_i(m)-eps_i(m-2)) = {d.min():+.6f}")
h=np.array([[0,2.],[2.,0]])            # contact orbital has norm^2 2 on each side
print("  |T_e|/lambda = 2 x",max(np.abs(np.linalg.eigvalsh(secq(h,n)[0])).max() for n in range(3)),"; W/lambda=6x4=24; thresholds Gamma/48:",[f"{g}: {g/48:.4e}" for g in (.0075,.0079,.007928,.00539)])
A={n:None for n in (5,6)}
def E(lam,ph,a,b):
    z=ph[0]+ph[1]; h=np.zeros((10,10),complex); h[:5,:5]=-T; h[5:,5:]=-T; h[:5,5:]=-lam*z*np.outer(om,om); h[5:,:5]=-lam*np.conj(z)*np.outer(om,om)
    Ha,oa=secq(h,a); Hb,ob=secq(h,b); d=U*(oa-.5)@(ob-.5).T-2*e0; HbT=Hb.T; na,nb=len(Ha),len(Hb)
    f=lambda x:(lambda X:(Ha@X+X@HbT+d*X).ravel())(x.reshape(na,nb))
    v0=np.random.default_rng(1).normal(size=na*nb)+0j
    w=eigsh(LinearOperator((na*nb,)*2,matvec=f,dtype=complex),k=2,which="SA",ncv=48,tol=1e-9,v0=v0,maxiter=4000,return_eigenvectors=False); return min(w)
print("8 two triangle blocks, bonds with phases 1 and s*exp(0.9i), W=8 lambda, fixed electron numbers 10,11,12:")
good=True
for lam in (1e-4,4e-4):
    r={}
    for s in (1,-1):
        ph=(1,s*np.exp(.9j)); r[s]=[E(lam,ph,5,5),E(lam,ph,6,5),E(lam,ph,6,6)]
    m=math.sqrt(.0079*(.0079-16*lam)); q=r[1]; good&=all(2*x[1]-x[0]-x[2]>=2*m for x in r.values())
    print(f"  lambda={lam}: E(10)={q[0]:.3e} E(12)={q[2]:.3e}; 2E(11)-E(10)-E(12)={2*q[1]-q[0]-q[2]:.6f} (s=-1: {2*r[-1][1]-r[-1][0]-r[-1][2]:.6f}) >= 2m={2*m:.6f}; E(10,-)-E(10,+)={r[-1][0]-r[1][0]:+.2e}"); mem()
mem(); good&=abs(G-.007928)<1e-6 and lev[3][0]>.45 and lev[1][0]>3.6
print("RESULT ok" if good else "RESULT FAILED"); sys.exit(0 if good else 1)

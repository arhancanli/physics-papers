# Tests, group a, program 1 (floating point; below 100 MB, some seconds).
# Parts 1, 2: Lemma 5.2, the upper bound for e(phi) and Lemma 5.3 for chains (d=1) of 3 and 4 rotors, charge basis with |n| <= 3, sparse matrices.
# Part 3: Theorem 2.2 with the matter replaced by the scalar energy a S dist(phi, 2 pi Z)^2 on a grid.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, resource, sys
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>200e6: print("STOP memory"); sys.exit(1)
c=3; q=2*c+1
N1=sp.diags(np.arange(-c,c+1.)); R=sp.diags(np.ones(q-1),-1); I=sp.identity(q)   # R = e^{i theta}
def op(A,x,n):
    M=sp.identity(1)
    for k in range(n): M=sp.kron(M,A if k==x else I,format='csr')
    return M
def low(H):
    w,v=sla.eigsh(H.tocsc(),k=1,which='SA'); return w[0],v[:,0]
bad=0
# 1. e(phi)-e(0) (bar between two frozen islands) >= D(phi) (homogeneous ring), d=1; 2. fluctuation bound for sum f n
for L in (3,4):
  for U,J in ((1.,1.),(1.,3.),(4.,1.),(.5,2.)):
    n=[op(N1,x,L) for x in range(L)]; r=[op(R,x,L) for x in range(L)]
    def ring(p):
        H=sum(U/2*a@a for a in n).astype(complex)
        for x in range(L):
            y=(x+1)%L; h=r[y]@r[x].T*np.exp(-1j*(p if y==0 else 0)*-1)
            H=H-J/2*(h+h.getH())
        return low(H)[0]
    K=L-1; nb=[op(N1,x,K) for x in range(K)]; rb=[op(R,x,K) for x in range(K)]
    def bar(p):
        H=sum(U/2*a@a for a in nb).astype(complex)
        for x in range(K-1): h=rb[x+1]@rb[x].T; H=H-J/2*(h+h.getH())
        H=H-J/2*(rb[0]+rb[0].getH())
        h=rb[K-1].T*np.exp(1j*p); H=H-J/2*(h+h.getH())
        return low(H)
    R0,(B0,v0)=ring(0),bar(0)
    m=min((bar(p)[0]-B0)-(ring(p)-R0) for p in (.3,1.,2.,3.,np.pi)); mu=max((bar(p)[0]-B0)-J*p*p/2/L for p in (.3,1.,2.,3.,np.pi))
    f=[1-j/L for j in range(1,L)]; B=sum(a*b for a,b in zip(f,nb)); Q=np.linalg.norm(B@v0)**2
    g=[0]+f+[0]; cf=sum((g[i+1]-g[i])**2 for i in range(L)); bd=.5*np.sqrt(J*cf*sum(a*a for a in f)/U)
    bad+=(m<-1e-9)+(Q>bd)+(mu>1e-9)
    print(f"L={L} U={U} J={J}: min[e-gain - ring gain]={m:.4f} max[e-gain - J phi^2/2L]={mu:.4f}  Q={Q:.4f} <= {bd:.4f}")
guard()
# 3. Theorem A with a scalar matter energy e(phi)=a S dist(phi,2 pi Z)^2 (worst case allowed by the hypothesis, A_+=2a)
def ringA(C,aS,k,ell,n=1601):
    th=2*k/(ell*aS); K=2*aS+1/ell; z=.568*np.sqrt(K/C); gg=aS*np.pi**2*(1-th**2)/8
    x=np.linspace(-np.pi,np.pi,n+2)[1:-1]; h=x[1]-x[0]; phi=x+2*np.pi*k
    H=sp.diags([np.full(n-1,-1/(2*C*h*h)),1/(C*h*h)+phi**2/2/ell+aS*x**2,np.full(n-1,-1/(2*C*h*h))],[-1,0,1]).tocsc()
    w,v=sla.eigsh(H,k=1,sigma=0); E=w[0]; v=v[:,0]/np.sqrt(h)
    kap=np.sqrt(C*gg); rho=kap*np.pi*(1-th)/2
    s=np.clip((np.pi-abs(x))*kap,0,1); chi=np.where(s<.5,2*s*s,1-2*(1-s)**2)
    u=chi*v; nu=np.sqrt(h)*np.linalg.norm(u); eps=np.sqrt(h)*np.linalg.norm(H@u-E*u)/nu
    ok1=E-(2*np.pi*k)**2/2/ell<=z; ok2=z<=gg; b=41*aS*np.exp(-rho); mean=h*np.sum(phi*v*v)
    force=h*np.sum((-2*aS*x)*v*v)          # matter current -h'(phi)
    print(f"C={C} aS={aS} k={k} l={ell}: theta={th:.2f} zero point {E-(2*np.pi*k)**2/2/ell:.3f}<={z:.3f} {ok1}; z<=g {ok2}; rho={rho:.2f} eps={eps:.2e} <= {b:.2e} {eps<=b}; current {force:.4f} = <phi>/l {mean/ell:.4f}")
    return (not ok1)+(ok2 and rho>2.5 and eps>b)
for a in ((4.,5.,1,4.),(10.,5.,1,4.),(10.,5.,2,4.),(20.,3.,3,10.),(40.,2.,1,2.),(60.,3.,1,.9)): bad+=ringA(*a)
guard(); print("max rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); print("RESULT",("FAIL %d"%bad) if bad else "all tests passed"); sys.exit(1 if bad else 0)

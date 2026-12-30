"""A = 20, lowest order: four nucleons in the 2s1d shell, space-symmetric states (4 bosons in 6 orbitals, 126 states) with the field of the core of 16.
pair attraction exp(-r^2/a^2)[(1-M)+M P] or r^4 (strong-coupling limit).  Floating point.  usage: python3 -I -B neon.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()
import numpy as np, itertools, math
def herm(n):  # polynomial coefficients of normalised HO function without gaussian (weight pi^{-1/2} e^{-x^2})
    return {0:[1.0],1:[0,math.sqrt(2)],2:[-1/math.sqrt(2),0,math.sqrt(2)],3:[0,-math.sqrt(3),0,2/math.sqrt(3)]}[n]
def mom2(C,p,q):  # <x^p y^q>, cov C
    from math import comb,factorial
    tot=0
    if (p+q)%2: return 0.
    for k in range(min(p,q)+1):
        if (p-k)%2 or (q-k)%2: continue
        df=lambda n: 1 if n<=0 else math.prod(range(n-1,0,-2))
        tot+=comb(p,k)*comb(q,k)*factorial(k)*C[0][1]**k*df(p-k)*C[0][0]**((p-k)//2)*df(q-k)*C[1][1]**((q-k)//2)
    return tot
NM=3
def tab1(lam,extra=0):  # T[a,b,c,d]=<ab|(x-y)^extra e^{-lam(x-y)^2}|cd>
    M=np.array([[1+lam,-lam],[-lam,1+lam]]); C=np.linalg.inv(M)/2; dt=1/math.sqrt(np.linalg.det(M))
    T=np.zeros((NM,)*4)
    for ix in itertools.product(range(NM),repeat=4):
        P=np.polynomial.polynomial.polymul(herm(ix[0]),herm(ix[2])); Q=np.polynomial.polynomial.polymul(herm(ix[1]),herm(ix[3]))
        s=0
        for i,a in enumerate(P):
            for j,b in enumerate(Q):
                if a*b:
                    for k in range(extra+1): s+=a*b*math.comb(extra,k)*(-1)**k*mom2(C,i+extra-k,j+k)
        T[ix]=s*dt
    return T
orb=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
def full(kind,lam=1.):
    n=len(orb); O=np.zeros((n,)*4)
    if kind=='gauss': Ts=[[tab1(lam)]*3]
    elif kind=='quart':
        t0,t2,t4=tab1(0),tab1(0,2),tab1(0,4)
        Ts=[[t4 if d==e else t0 for d in range(3)] for e in range(3)]
        for a,b in ((0,1),(0,2),(1,2)): Ts+=[[t2 if d in(a,b) else t0 for d in range(3)]]*2
    idx=np.array(orb)
    for T in Ts:
        X=1
        for d in range(3): X=X*T[d][np.ix_(idx[:,d],idx[:,d],idx[:,d],idx[:,d])]
        O=O+X
    return O
val=list(range(4,10)); core=list(range(4))
def bos_basis(N=4,m=6): return [c for c in itertools.product(range(N+1),repeat=m) if sum(c)==N]
B=bos_basis(); BI={b:i for i,b in enumerate(B)}
def onebody(h):
    M=np.zeros((len(B),)*2,complex)
    for j,b in enumerate(B):
        for c in range(6):
            if b[c]==0: continue
            b1=list(b);f=math.sqrt(b1[c]);b1[c]-=1
            for a in range(6):
                if h[a,c]==0: continue
                b2=b1.copy();f2=math.sqrt(b2[a]+1);b2[a]+=1; M[BI[tuple(b2)],j]+=h[a,c]*f*f2
    return M
def twobody(v):
    M=np.zeros((len(B),)*2)
    for j,b in enumerate(B):
        for c in range(6):
            if not b[c]: continue
            b1=list(b);f1=math.sqrt(b1[c]);b1[c]-=1
            for d in range(6):
                if not b1[d]: continue
                b2=b1.copy();f2=f1*math.sqrt(b2[d]);b2[d]-=1
                for a in range(6):
                    b3=b2.copy();f3=f2*math.sqrt(b3[a]+1);b3[a]+=1
                    for e in range(6):
                        if v[a,e,c,d]==0: continue
                        b4=b3.copy();f4=f3*math.sqrt(b4[e]+1);b4[e]+=1; M[BI[tuple(b4)],j]+=.5*v[a,e,c,d]*f4
    return M
# angular momentum on the 10 orbitals: L_z = -i(x d_y - y d_x) = i(a_x a_y^+ - a_y a_x^+)...
def Lop(p,q):
    n=len(orb);M=np.zeros((n,n),complex)
    for j,o in enumerate(orb):
        for (up,dn,s) in ((p,q,-1j),(q,p,1j)):   # a_p^+ a_q * (-i) + i a_q^+ a_p
            if o[dn]:
                o2=list(o);f=math.sqrt(o2[dn]);o2[dn]-=1;f*=math.sqrt(o2[up]+1);o2[up]+=1
                M[orb.index(tuple(o2)),j]+=s*f
    return M
Ls=[Lop(0,1)[4:,4:],Lop(1,2)[4:,4:],Lop(2,0)[4:,4:]]
LL=[onebody(l) for l in Ls]; L2=sum(l@l for l in LL).real

def levels(kind,lam,m):
    O=full(kind,lam); D=np.einsum('acbc->ab',O[:,:4][:,:,:,:4]); X=np.einsum('accb->ab',O[:,:4][:,:,:4,:])
    U=((4-5*m)*D+(5*m-1)*X)[4:,4:]; H=twobody(O[4:,4:,4:,4:])+onebody(U).real
    e,Y=np.linalg.eigh(-H+1e-9*L2); y={}
    for i in range(len(e)): y.setdefault(int(round(np.sqrt(Y[:,i]@L2@Y[:,i]+.25)-.5)),e[i]-e[0])
    return y
for kind,a,m in (('quart',float('inf'),0.),('gauss',.5,0.),('gauss',1.,0.),('gauss',2**.5,0.),('gauss',2.,0.),('gauss',.5,.6),('gauss',1.,.6),('gauss',2**.5,.6),('gauss',2.,.6)):
    y=levels(kind,1. if kind=='quart' else 1/a**2,m); print(f"a={a:.4g} M={m}: ground state L={min(y,key=y.get)}  E4/E2 {y[4]/y[2]:.4f}  E6/E2 {y[6]/y[2]:.4f}  E8/E2 {y[8]/y[2]:.4f}",flush=True)
print("RESULT done")

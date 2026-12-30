# tests: (1) Lemma 2.1(b) on random triangles; (2) the constant 36 of Lemma 2.2; (3) Lemma 3.1 on random matrices; (4) coherent states of one spin
# usage: python3 triangle_test.py        numpy, scipy; last line must be RESULT ok
import numpy as np, scipy.linalg as la
rng=np.random.default_rng(1)
def e0(v):                      # v[...,3 spins,3 comps], Delta=0
    m=v[...,:2].sum(-2); return .25*((m**2).sum(-1)+(v[...,2]**2).sum(-1))
def unit(x): return x/np.linalg.norm(x,axis=-1,keepdims=True)
bad=0; mn=9; Cg=0
w=np.exp(-2j*np.pi*np.arange(3)/3)
for k in range(60):
    v=rng.normal(size=(200000,3,3)); v[...,2]*=rng.choice([0,.1,.5,1,3]); v=unit(v)
    if k%2: # near the threshold: mix with ground state
        g=np.array([[1,0,0],[-.5,3**.5/2,0],[-.5,-3**.5/2,0]]); v=unit(g+rng.uniform(0,1.5)*v)
    c=np.stack([v[:,i,0]*v[:,(i+1)%3,1]-v[:,i,1]*v[:,(i+1)%3,0] for i in range(3)],1)
    same=(c>0).all(1)|(c<0).all(1); e=e0(v)
    mn=min(mn,e[~same].min(initial=9)); bad+=((e<.25)&~same).sum()
    pos=(c>0).all(1)&(e<.25)
    a=(v[...,0]+1j*v[...,1])*w; z=v[...,2]
    G=sum(abs(a[:,i]-a[:,j])**2+(z[:,i]-z[:,j])**2 for i,j in((0,1),(1,2),(2,0)))
    Cg=max(Cg,(G[pos]/e[pos]).max())
print("sign lemma violations",bad,"min e with mixed signs",mn,"C_g sampled",Cg)
def spin(S):
    m=np.arange(S,-S-1,-1); d=len(m); Sp=np.diag(np.sqrt(S*(S+1)-m[1:]*(m[1:]+1)),1)
    return (Sp+Sp.T)/2+0j,(Sp-Sp.T)/2j,np.diag(m)+0j
def kron(*o):
    r=np.eye(1)
    for x in o: r=np.kron(r,x)
    return r
# (3) S(nu||rho) <= Tr nu K - log q + (beta/2q)|Tr rho[G,[G,H]]| on random matrices
worst=-9
for t in range(300):
    n=rng.integers(2,7); X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); H=(X+X.conj().T)*rng.uniform(.1,2)
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); K=(X+X.conj().T)*rng.uniform(.1,2)
    rho=la.expm(-H); rho/=np.trace(rho).real; G=la.expm(K/2); q=np.trace(rho@G@G).real; nu=G@rho@G/q
    lhs=np.trace(nu@(la.logm(nu)-la.logm(rho))).real
    c=G@H-H@G; dc=np.trace(rho@(G@c-c@G)).real
    worst=max(worst,lhs-(np.trace(nu@K).real-np.log(q)-dc/(2*q)))
print("entropy inequality, max(lhs-rhs)",worst)
# (4) coherent state formulas for one spin; Q(v)=S/(S+1)
for S in(.5,1,1.5,2):
    Sx,Sy,Sz=spin(S); u,wt=np.polynomial.legendre.leggauss(12); T=0;I=0
    d=int(2*S+1); top=np.zeros(d); top[0]=1
    for c,ww in zip(u,wt):
        for ph in np.arange(12)*2*np.pi/12:
            v=la.expm(-1j*ph*Sz)@la.expm(-1j*np.arccos(c)*Sy)@top; P=np.outer(v,v.conj())*d*ww/2/12
            I=I+P; T=T+c*P
    dev=max(abs(I-np.eye(d)).max(),abs(T-Sz/(S+1)).max()); print("spin",S,"deviation",dev); bad+=dev>1e-12

print("RESULT ok" if bad==0 and mn>=.25 and Cg<=36 and worst<1e-9 else "RESULT FAIL")

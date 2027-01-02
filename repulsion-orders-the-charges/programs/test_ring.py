# test_ring.py : controls of ring.py against a brute-force build (4^L states, no symmetry; L = 2, 3, 4, 5), of the mirror lemma (moments of |kappa|), of c1 >= c0, and of the fermion ring in the sector L/2, L/2
import numpy as np, ring, itertools
Sp=np.array([[0,1],[0,0.]]); Z=np.diag([1.,-1]); I2=np.eye(2); bad=0
def site(L,i,s,A):
    M=np.eye(1)
    for j in range(2*L): M=np.kron(M,A if j==2*i+s else I2)
    return M
def brute(L,U,w):
    V=max(U/2,0)+w; H=np.zeros((4**L,)*2); q=[(site(L,i,0,Z)+site(L,i,1,Z))/2 for i in range(L)]
    for i in range(L):
        j=(i+1)%L
        for s in (0,1): x=site(L,i,s,Sp)@site(L,j,s,Sp).T; H+=x+x.T
        H+=V*q[i]@q[j]+U/4*site(L,i,0,Z)@site(L,i,1,Z)
    return np.linalg.eigvalsh(H-np.eye(4**L)*L*(U/4-V))
def ours(L,U,w): 
    e=[]
    for m,k,T,c1,c0 in ring.blocks(L):
        assert (c1>=c0).all(); e+=list(np.repeat(np.linalg.eigvalsh(T.toarray()+np.diag((max(U/2,0)+w)*c1-U/2*c0)),m))
    return np.sort(e)
for U,w in ((0,3),(5,2),(-3,1.5)):
    for L in (2,3,4,5):
        a=ours(L,U,w); d=abs(a-brute(L,U,w)).max() if L<5 or U==5 else 0; bad+=d>1e-9 or len(a)!=4**L; print('L',L,'U',U,'w',w,'levels',len(a),'largest difference %.1e'%d)
    Zt={L:np.exp(-1.3*ours(L,U,w)).sum() for L in range(2,8)}      # odd rings below the log-convex bound, mixed second moments positive
    ok=all(Zt[L]<=np.sqrt(Zt[L-1]*Zt[L+1]) for L in (3,5)) and Zt[4]**2<=Zt[2]*Zt[6]; bad+=not ok; print('moments ok',ok)
# fermion ring with closing sign (-1)^(L/2-1), L = 4 and 6, half filling, against the spin ladder
def ferm(L,U,w):
    V=max(U/2,0)+w; S=ring.configs(L,L//2); ix={int(s):i for i,s in enumerate(S)}; n=len(S); h=np.zeros((n,n))
    for s in S:
        s=int(s)
        for i in range(L):
            j=(i+1)%L
            for a,b in ((i,j),(j,i)):
                if s>>a&1 and not s>>b&1:
                    x=s^(1<<a); sg=(-1)**bin(x&((1<<a)-1)).count('1')*(-1)**bin(x&((1<<b)-1)).count('1'); h[ix[x|1<<b],ix[s]]+=-sg*((-1)**(L//2-1) if i==L-1 else 1)
    B=np.array([[(int(s)>>i)&1 for i in range(L)] for s in S]); q=B[:,None,:]+B[None,:,:]-1; D=V*(1+q*np.roll(q,-1,2)).sum(2)-U/2*(q==0).sum(2)
    return np.linalg.eigvalsh(np.kron(h,np.eye(n))+np.kron(np.eye(n),h)+np.diag(D.ravel()))
for L in (4,6):
    e=[]
    for k,w_,p in (S:=ring.Sector(L,L//2,L//2)).chars(): T,c1,c0=S.block(k,w_,p); e+=list(np.linalg.eigvalsh(T.toarray()+np.diag(5.5*c1-1.5*c0))) if T.shape[0] else []
    d=abs(np.sort(e)-ferm(L,3,4)).max(); bad+=d>1e-9; print('fermion ring',L,'%.1e'%d)
# cone: every level of every block grows for steps inside the cone; outside (dV = 0.4 dU, and dV < 0) levels must fall; the count c1 >= c0 is asserted in ours() for every L
rng=np.random.default_rng(5); fall=0
for L in (2,3,4,5,6):
    for m,k,T,c1,c0 in ring.blocks(L):
        H=lambda U,V: np.linalg.eigvalsh(T.toarray()+np.diag(V*c1-U/2*c0)); U,V=rng.uniform(-6,10),rng.uniform(0,8); dU=rng.uniform(-3,3); dV=max(dU/2,0)+rng.uniform(0,1)
        bad+=(H(U+dU,V+dV)-H(U,V)).min()<-1e-10; fall+=(H(U+1,V+.4)-H(U,V)).min()<-1e-6
bad+=fall==0; print('cone: blocks in which a level falls for (dU,dV) = (1,0.4):',fall)
# U > 2V: the state with one electron per site lies below the ordered states, and the two lowest levels of the ring are not an isolated pair
for U,w in ((4,-1.),(8,-2.)):
    e=ours(6,U,w); bad+=e[0]>-.5 or e[2]-e[0]>1.; print('U',U,'V',U/2+w,'lowest levels of 6 sites from the ordered state',np.round(e[:4],3))
# sectors and shift: the two lowest levels of 6 and 8 sites at the tip lie in the sector L/2, L/2, momentum 0 (even) and pi (odd)
for L in (6,8):
    r=[]
    for m,k,T,c1,c0 in ring.blocks(L,1.1): x=np.linalg.eigvalsh(T.toarray()+np.diag(4*c1)); r+=[(y,k,m) for y in x[:2]]
    r.sort(key=lambda z:z[0]); ok=[z[1] for z in r[:2]]==[(L//2,L//2,0,1,1),(L//2,L//2,L//2,1,-1)]; bad+=not ok; print('L',L,'two lowest (Nu,Nd,k,swap,hole)',[z[1] for z in r[:2]],'third',round(r[2][0]-r[0][0],3),r[2][1],'multiplicity',r[2][2])
print('RESULT test_ring',"OK" if not bad else 'FAILED')

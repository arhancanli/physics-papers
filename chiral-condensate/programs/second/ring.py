# Gaussian domination on a ring of L sites, SU(3), exact Weyl integration; det = prod_a (T+2 cos th_a), T = trace of the transfer matrices (antiperiodic). Allowed 1/c = 3; control: a constant c = 1/2
import numpy as np
rng=np.random.default_rng(3); n=48; t=2*np.pi*np.arange(n)/n; a,b=np.meshgrid(t,t); th=[a,b,-a-b]; z=[np.exp(1j*x) for x in th]
w=abs((z[0]-z[1])*(z[1]-z[2])*(z[0]-z[2]))**2; w/=w.sum()
def Z(ms):
    T=np.eye(2,dtype=complex)
    for m in ms: T=T@np.array([[m,1],[1,0]])
    T=np.trace(T); p=1
    for x in th: p=p*(T+2*np.cos(x))
    return (w*p).sum()
ok=True; top=0
for L in (4,6,8):
    P=np.linalg.pinv(2*np.eye(L)-np.roll(np.eye(L),1,0)-np.roll(np.eye(L),-1,0)); eps=(-1)**np.arange(L); r=[-9,-9]
    print("L",L,"z(0)=%.6f"%Z(np.zeros(L)).real,"z even in m:",abs(Z(.7*np.ones(L))-Z(-.7*np.ones(L)))<1e-9,end=" ")
    for k in range(40000):
        m=rng.choice([0,.01,.1,.5,1,2]); f=rng.normal(size=L); 
        if k%4==0: f=np.zeros(L); i=rng.integers(L); f[i]=1; f[(i+1)%L]=-1
        f-=f.mean(); f*=rng.choice([.03,.1,.3,1,2,4,8]); q=0.5*f@P@f; z0=Z(m*np.ones(L)).real
        for j,g in enumerate((f,1j*eps*f)): r[j]=max(r[j],np.log(abs(Z(m+g))/z0)/q)
    print("max log(Z(h)/Z(0))/( <phi,(-Lap)^-1 phi>/2 ) scalar %.4f pion %.4f ; allowed 1/c = 3 ; a constant c=1/2 (allowed 2) would be"%tuple(r),"violated" if max(r)>2 else "not violated here")
    ok&=max(r)<=3 and abs(Z(np.zeros(L))-6)<1e-9; top=max(top,max(r))
print("RESULT ring","PASS" if ok and top>2 else "FAIL","(largest ratio %.3f; allowed 3; the control 2 must be exceeded)"%top)

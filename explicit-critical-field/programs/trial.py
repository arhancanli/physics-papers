# exact (rational) energies of products of 2x2x2 cluster states: 6g = kinetic energy per site, nu = density. e(mu) >= 6g + mu nu.
# usage: trial.py          compares with trial.json;    trial.py write     writes trial.json
import itertools,json,os,sys
from fractions import Fraction as F
import numpy as np
s=list(itertools.product((0,1),repeat=3));ix={t:i for i,t in enumerate(s)}
B=[(ix[t],ix[tuple(t[k]|(k==j) for k in range(3))]) for t in s for j in range(3) if t[j]==0]   # 12 intra bonds
X=[(ix[tuple(t[k]|(k==j) for k in range(3))],ix[t]) for t in s for j in range(3) if t[j]==0]     # 12 inter bonds per cube: (upper face site, lower face site of the next cube)
def float_state(mu):
    N=256;st=np.arange(N);S=[]
    for i in range(8):
        M=np.zeros((N,N));m=(st>>i)&1==1;M[st[m]^(1<<i),st[m]]=1;S.append(M)
    H=np.zeros((N,N))
    for a,b in B: H-=S[a].T@S[b]+S[b].T@S[a]
    num=np.array([bin(i).count('1') for i in range(N)]);H-=mu*np.diag(num);v=.45
    for it in range(80):
        K=H-3*v*sum(x+x.T for x in S);w,U=np.linalg.eigh(K);x=np.abs(U[:,0]);v2=x@(S[0]@x)
        if abs(v2-v)<1e-12: break
        v=v2
    return x
def exact(x,scale=10**5):
    a=[int(round(t*scale)) for t in x];n=sum(t*t for t in a)
    T=0
    for p,q in B:
        for c in range(256):
            if (c>>p)&1==0 and (c>>q)&1==1: T+=2*a[c]*a[c^(1<<p)^(1<<q)]
    V=[sum(a[c]*a[c^(1<<i)] for c in range(256) if (c>>i)&1) for i in range(8)]
    kin=F(T,n)+sum(2*F(V[p],n)*F(V[q],n) for p,q in X)
    nu=F(sum(bin(c).count('1')*a[c]*a[c] for c in range(256)),n)/8
    return kin/8,nu
if __name__=='__main__':
    out=[]
    for m2 in range(0,-11,-1):
        mu=m2/2;k,nu=exact(float_state(mu))
        out.append((mu,float(int(k*10**7))/10**7,float(int(nu*10**7))/10**7))
        print(mu,'6g %.7f nu %.7f'%(float(k),float(nu)),'e %.6f'%(float(k)+mu*float(nu)),'product %.6f'%((6+mu)**2/24))
    q=os.path.join(os.path.dirname(os.path.abspath(__file__)),'trial.json')
    if sys.argv[1:]==['write']: json.dump(out,open(q,'w'))
    old=json.load(open(q));dif=max(abs(x-y) for u,v in zip(out,old) for x,y in zip(u,v))
    print('trial.json: largest difference %.1e'%dif,'as expected' if len(old)==len(out) and dif<2e-7 else 'PROBLEM')

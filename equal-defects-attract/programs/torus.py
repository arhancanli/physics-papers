# Honeycomb torus, U = 0, one missing site in each half: matrix z(l, image of l') over all sites l, l' of one half.
# Bond direction y, 2M rows along y, K cells across. Condition (S) needs the hopping antiperiodic along y.
import numpy as np
def run(K,M,sy,sx,T):
    A=[(i,j) for j in range(2*M) for i in range(2*K) if (i+j)%2==0]; ia={a:n for n,a in enumerate(A)}; n=len(A); h=np.zeros((2*n,2*n))
    def b(i,j):
        s=1.
        if j<0: j+=2*M; s*=sy
        if i<0: i+=2*K; s*=sx
        if i>=2*K: i-=2*K; s*=sx
        return n+ia[i,j],s
    for (i,j),a in ia.items():
        for di,dj in((0,0),(1,-1),(-1,-1)): q,s=b(i+di,j+dj); h[a,q]-=s; h[q,a]-=s
    # image: A(i,j) -> B(i,-j)
    L=[(ia[a],n+ia[a[0],(-a[1])%(2*M)]) for a in A if a[1]==0 or a[1]>M]+[(n+ia[a],ia[a[0],(-a[1])%(2*M)]) for a in A if a[1]>=M]
    assert len(L)==n and len({x for p in L for x in p})==2*n
    lz=np.zeros((n,n))
    for p in range(n):
        for q in range(n):
            k=np.delete(np.arange(2*n),[L[p][0],L[q][1]]); e=np.linalg.eigvalsh(h[np.ix_(k,k)]); lz[p,q]=2*np.logaddexp(e/2/T,-e/2/T).sum()
    d=np.diag(lz)/2; C=lz-d[:,None]-d[None,:]; off=C[~np.eye(n,dtype=bool)]
    return float(np.linalg.eigvalsh(np.exp((C+C.T)/2)).min()),float((-2*off).min())
import sys; bad=0
for T in(.1,.5):
    for K,M,sy,sx in((3,2,-1,1),(3,3,-1,1),(4,2,-1,-1),(4,2,-1,1),(3,2,1,1),(4,2,1,1)):
        m,g=run(K,M,sy,sx,T); ok=m>-1e-10 and g>0; bad+=sy==-1 and not ok
        print('T',T,'K',K,'rows',2*M,'along',sy,'across',sx,'lowest eigenvalue %.2e'%m,'smallest gap/T %.2e'%g,'' if sy==-1 else '(wrong sign along the bonds: not covered by the theorem; no violation seen here)' if ok else '(wrong sign: violated)',flush=True)
# other method for the sheet: eigenvalues of a torus of 12 x 16 rows, T = .1, against the frequency sum of sheet.py
def energy(K,M,T,miss):
    A=[(i,j) for j in range(2*M) for i in range(2*K) if (i+j)%2==0]; ia={a:n for n,a in enumerate(A)}; n=len(A); h=np.zeros((2*n,2*n))
    for (i,j),a in ia.items():
        for di,dj in((0,0),(1,-1),(-1,-1)): q=n+ia[(i+di)%(2*K),(j+dj)%(2*M)]; h[a,q]=h[q,a]=1. if j+dj<0 else -1.
    k=np.delete(np.arange(2*n),[ia[0,6]]*(len(miss)>0)+[n+ia[0,(6+x)%(2*M)] for x in miss if x!='one']); e=np.linalg.eigvalsh(h[np.ix_(k,k)]); return -2*T*np.logaddexp(e/2/T,-e/2/T).sum()-len([m for m in np.setdiff1d(np.arange(2*n),k)])*T*np.log(4)
from sheet import B,S
b=dict(zip(S,B(T=.1))); f0=energy(12,8,.1,[]); f1=energy(12,8,.1,['one'])
for s,d in((1,0),(4,2),(7,4),(2,-2),(5,-4),(8,-6)):
    x=2*f1-f0-energy(12,8,.1,[d]); print('T .1, s',s,'torus %.4f'%x,'sheet %.4f'%b[s]); bad+=abs(x-b[s])>3e-3
print('torus.py:','FAILED' if bad else 'ALL PASSED'); sys.exit(bool(bad))

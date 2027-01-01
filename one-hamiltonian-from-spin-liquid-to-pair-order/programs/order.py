# own program: W_k, <B+B>_k and order bounds on a small torus from the vectors themselves; order.py Lx Ly kmax
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *
L=small(int(sys.argv[1]),int(sys.argv[2])); n=L.n
for name,g in (('flux',L.flux()),('uniform',np.ones(len(L.bonds),int))):
    b=[(L.bonds[j][2],L.bonds[j][3],g[j]) for j in range(len(g))]; c,v=np.zeros(1,np.int64),np.ones(1); W=[1.0]; BBd=[]
    for k in range(1,int(sys.argv[3])+1):
        c,v=addpairs(c,v,b,n); BBd.append(float(v@v)/W[-1]); v=v/k; W.append(float(v@v)); peak()
        if W[-1]<1e-12: break
    K=len(W)-1; ok=all(W[k]*2**k>=1-1e-9 for k in range(K+1)) and all((k/n)**2*W[k]/W[k-1]<=1-2*(k-1)/n+1e-12 for k in range(1,K+1)); print('order.py',name,'passed' if ok else 'FAILED')
    if not ok: sys.exit(1)
    print(name,'V',n,'W_k',[round(x,6) for x in W],'2^k W_k',[round(x*2**i,4) for i,x in enumerate(W)])
    print('   x^2 W_k/W_(k-1) = <B B+>_(k-1)/V^2 :',[round((k/n)**2*W[k]/W[k-1],5) for k in range(1,K+1)],' bound delta_(k-1) =',[round(1-2*(k-1)/n,4) for k in range(1,K+1)],' W_k>=2^-k:',all(W[k]*2**k>=1-1e-9 for k in range(K+1)))
print('peak',peak())

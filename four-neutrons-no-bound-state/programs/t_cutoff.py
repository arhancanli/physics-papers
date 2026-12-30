# The logs of program 2 in logs/p2 come from a version of cutoff_err that kept only the boxes with a/2-9<b<2a+9. The present version adds all boxes b<=4.3 R. This program computes both parts for all 95 values of q
# and shows that no printed digit of a result changes: the two parts add in squares.  usage: t_cutoff.py [first last]
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from p2_steps import *
def parts(q,R=26.,g=1.,wmax=2.2,**k):
    E=2*q*q/3; br=breaks(q,R,g,wmax); R=br[-1]; Wr=cellweights(q,br)[1]; Wt=tailweights(q,R); a=R*1.05**np.arange(0,31); a=np.unique(np.concatenate([np.arange(R,R*1.5,.35),a[a>R*1.5]])); b=np.unique(np.concatenate([np.arange(0,1.2*R,.15),np.arange(1.2*R,a[-1],.35)])); ce=np.clip(np.searchsorted(br,(b[:-1]+b[1:])/2)-1,0,len(br)-2); Wb=np.where((b[:-1]<R)[:,None],Wr[ce],Wt); wb=(b[1:]**3-b[:-1]**3)/3; v=[0.,0.]
    for a1,a2 in zip(a[:-1],a[1:]):
        near=(b[1:]>a1/2-9)&(b[:-1]<2*a2+9)
        for i,g_ in enumerate((near,~near)):
            if g_.any(): v[i]+=realband(np.full(g_.sum(),a1),np.full(g_.sum(),a2),b[:-1][g_],b[1:][g_],wb[g_]*(a2**3-a1**3)/3,Wt[None,:],Wb[g_],E)
    return sqrt(2)*cutoff_err(q,R,br,Wr,E),sqrt(2*v[0]),sqrt(2*v[1])
Q=qgrid(); i0,i1=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (0,len(Q)-1); W=[0,0]
for i in range(i0,i1+1):
    n,o,f=parts(Q[i],**{k:v for k,v in opts(Q[i]).items() if k in ('R','g','wmax')}); W=[max(W[0],n-o),max(W[1],f)]; print('P%02d q %.6g cut-off term now %.6e, before %.6e, added boxes alone %.2e, difference %.1e'%(i,Q[i],n,o,f,n-o),flush=True)
print('RESULT cut-off term of values %d to %d: grows by at most %.1e, added boxes alone at most %.1e'%(i0,i1,W[0],W[1]),'OK' if W[0]<1e-7 else 'FAIL','MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))

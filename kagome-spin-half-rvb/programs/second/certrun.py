# certificate again from a candidate file, all sectors or a list (lines of different runs join only with equal checksum)
# certrun.py KIND:ROWS nA PROCS FILE [sectors]
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from red import *
import cert
k,rw=sys.argv[1].split(':'); hx=None if rw=='3' else rows_patch(int(rw)); c=np.load(sys.argv[4]); H=Red.__new__(Red); H.net=Net(k,hx,int(sys.argv[2])); W=H.W=Words(H.net); H.n,H.nl=H.net.n,H.net.nl; H.pool=Pool(int(sys.argv[3])); nA=H.net.nA; n=H.n
H.UA,H.UB=fusion(nA),fusion(n-nA); H.js=list(range(n+1)); H.cols={}; H.d={}; nu=np.ones(1); H.Ni={}
for _ in range(H.nl): nu=np.kron(nu,[1,RHO,0,0,0,0])
for j in H.js:
    p=0;l=[]
    for a in range(nA+1):
        for b in range(n-nA+1):
            if abs(a-b)<=j<=a+b and (a+b+j)%2==0: z=H.UA[(a,a)].shape[1]*H.UB[(b,b)].shape[1]; l.append((a,b,p,z)); p+=z
    H.cols[j]=l,p; H.d[j]=p; B=H.basis(j,j); x=B.T@W.mat(nu,j,j)@B; e,v=np.linalg.eigh((x+x.T)/2); H.Ni[j]=v/np.sqrt(e)@v.T
Z={}
for j in H.js: x=np.zeros((H.d[j],)*2,np.float32); x[np.tril_indices(H.d[j])]=c['Z%d'%j]; Z[j]=x+np.tril(x,-1).T
from exactsym import exact   # 30 Dec 2026: older candidates have the exchange symmetry only up to rounding; EPS is added to M
mu,v,l,q,_,_=exact((c['v']*c['mu'])@c['v'].T,c['l'],H.nl,float(os.environ.get('EPS','1e-9'))); cc=dict(t=float(c['t']),sgn=int(c['sgn']),mu=mu,v=v,l=l,q=q); sec=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else None
ok=cert.check(W,cc,lambda m:H.zsector(Z,m),H.pool,log=lambda *a,**b:print(*a,**dict(b,flush=True)),order=sec); print('RESULT CERTRUN %s sign %+d t %.6f %s'%(sys.argv[1],cc['sgn'],cc['t'],'CERTIFIED' if ok else 'NOT certified in all sectors'))

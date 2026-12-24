"""TEST from above (floating point), no splitting into block and tail: the form of (C1) evaluated by its definition on the finite space of a LARGER cutoff (argument 2), with the same S (functions B' of the
small cutoff are the first functions of each class there too). Its smallest eigenvalue must be >= 0 if (C1) is true, and close to the value of the check if the check is sharp."""
from cone1 import *
cfg=json.load(open(sys.argv[2]));S=load_S(cfg['S']);small=Op(trunc(loadsol(cfg['sol'])[1],*cfg['cut'])[0],250.,cfg['Lam'],8);q={k:max(0,len(small.U[k][1])-(2 if k[0]==0 else 1)) for k in small.U};keys=list(small.U);del small
c2=dict(cfg);c2['Lam']=float(sys.argv[1]);Re,O,A,B,form,N,_=setup(c2);n=O.n;I=np.arange(n);ka,et,de,th=[cfg[k] for k in ('kappa','eta','delta','theta')];L,D,_,_=O.inblock();del D;L[I,I]+=1;ai=np.zeros(n);bi=np.zeros(n)
for k,(a,U) in O.U.items(): ai[O.ix[k]]=A.on(k,a,U);bi[O.ix[k]]=B.on(k,a,U)
for i in range(n): L[i]+=th*ai[i]*bi
for s,g,_,_ in N: L[s,s]-=de*g
ng=dict(zip(O.U.keys(),[t[1] for t in N]));low=np.concatenate([np.arange(O.ix[k].start,O.ix[k].start+q[k]) for k in keys]).astype(int);assert len(low)==len(S);X=np.zeros((len(low),n));c=0
for k in keys: X[:,O.ix[k]]=S[:,c:c+q[k]]@ng[k][:q[k]];c+=q[k]
F=X.T@L[low];F+=L;del L;F-=et*(X.T@X);F[low]-=2*et*X;sym(F);F[I,I]-=ka+et;e=sl.eigh(F,eigvals_only=True,subset_by_index=[0,3],overwrite_a=True,check_finite=False)
pr('RESULT direct: cutoff %g, space of dimension %d (small block %d functions B\'), smallest eigenvalues of the form (C1) %.4e %.4e %.4e %.4e  %.0fs mem %.0f'%(c2['Lam'],n,len(low),*e,time.time()-T0,mem()))

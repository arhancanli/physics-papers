"""float solution -> certificate with exact dyadic entries (multiples of 2^-30). usage: mkcert.py SRC in.npz out.npz"""
import sys; sys.path.insert(0,sys.argv[1]); from tjw import *
d=dict(np.load(sys.argv[2],allow_pickle=False)); k,b,par=int(d['k']),int(d['b']),[float(v) for v in d['par']]; d.update({n:float(d[n]) if n in d else 0. for n in ('d1','d3','d2','d4','e0','eps')}); x=d['x'].astype(float); xmax=int(sys.argv[4]) if len(sys.argv)>4 else 99
inv={h:Inv(k-1,h) for h in range(1,min(2*k,2*k-2,xmax)+1)}; q=2.**30; out={}; o=0
for h,v in inv.items():
    xs=v.split(x[o:o+v.size]); o+=v.size
    for z in v.sec: B=v.block(xs,*z); B=np.rint((B+B.T)/2*q)/q; out['X_%d_%d_%d'%(h,z[0],z[1])]=B; out['key_%d_%d_%d'%(h,z[0],z[1])]=v.sec[z].key
Yi=Inv(b,0); assert o+Yi.size==len(x); ys=Yi.split(x[o:]); Y=np.zeros((4**b,4**b))
for zp,s in Yi.sec.items(): i=(s.d-5)@(4**np.arange(b)[::-1]); Y[np.ix_(i,i)]=Yi.block(ys,*zp)
Y=np.rint(Y*q)/q; R1=np.zeros((4,4)); R1[0,0]=1;R1[3,1]=1;R1[2,2]=-1;R1[1,3]=1; R=np.eye(1)
for _ in range(b): R=np.kron(R,R1)
Y=(Y+Y.T)/2; Y=(Y+R@Y@R.T)/2
K=Kappa(par,b,[4]); e_hat=np.ceil((d['e0']+2e-7)*2**24)/2**24
kap=min(K.low(N,Y)[0]-N*e_hat for N in range(k-1,7)); kap=np.floor((kap-1e-7)*2**24)/2**24
meta=dict(k=k,b=b,par=np.array(par),d1=d['d1'],d3=d['d3'],d2=d['d2'],d4=d['d4'],ehat=e_hat,kappa=kap,eps=np.floor((d['eps']-1.2e-5)*2**20)/2**20)
np.savez_compressed(sys.argv[3],Y=Y,**meta,**out); print({a:(v if np.ndim(v)==0 else list(v)) for a,v in meta.items()})

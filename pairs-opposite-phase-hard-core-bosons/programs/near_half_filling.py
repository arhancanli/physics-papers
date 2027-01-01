# Near half filling: sign of P_k for the modes with -1 < gamma_k < 0 at 39 values of V/2t from 1.05 to 12. About four minutes; not part of verify.sh.
import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'pairs_on_tori.py')).read().split('ok=True')[0])
g=np.concatenate([np.arange(1.05,3,.1),np.arange(3,12.01,.5)])
for dims,N in (((4,4),5),((4,4),6),((4,4),7),((4,4),8),((16,),8)):
    T=Torus(dims,N); ik=[i for i,x in enumerate(T.gam) if -1+1e-9<x<-1e-9]; m=max(max(T.P(T.gs(D))[ik]) for D in g); peak(); print(dims,N,'modes with -1 < gamma < 0, %d values of V/2t in 1.05..12: largest P_k %.2e'%(len(g),m),flush=True)

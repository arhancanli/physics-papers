#!/usr/bin/env python3
"""Floating point test of the symmetry step (iv) of Lemma 2: phases w_j with mean 0 on the hops of one bond drive NO pair current at first order if the cell has the symmetry (C2).
Even and odd plaquette joined by TWO bonds (a ring for pairs): hops lambda (-1)^j (1 + e^{i(ph + w_j)}). Printed: current dE/dph at ph = 0, divided by lambda^2 |w|, for |w| = .2, .1, .05.
Control that must fail: unequal site energies (the two cells still exact mirror images), and, in the symmetric cell, w with the mean |w|/2."""
import numpy as np, sys
src=open(__file__.replace('twist','open_row')).read().split('ring=lambda')[0]; exec(src)
ring=lambda o=0:[(i+o,j+o,1.,0.) for i,j in sq]; lam=.002; u=np.array([1.,.6,-.4,-1.2]); u/=np.linalg.norm(u); o=np.ones(4)/2
def run(d,v,name):
    d=np.array(d); e=lambda k:np.linalg.eigvalsh(ham(4,k,k,ring(),d).toarray())[0]; nu=(e(1)-e(2))/2; s=np.concatenate([nu+c1*lam**2+d,-(nu+c1*lam**2+d)]); out=[]
    for z in (.2,.1,.05):
        def E(ph): 
            ed=ring()+ring(4)+[(i,i+4,lam*(-1)**i,0.) for i in range(4)]+[(i,i+4,lam*(-1)**i,ph+z*v[i]) for i in range(4)]
            return min(sl.eigsh(ham(8,k,k,ed,s),k=1,which='SA',tol=1e-13,ncv=40)[0][0] for k in (3,4))
        out.append((E(.1)-E(-.1))/.2/lam**2/z)
    print("%-44s %s"%(name," ".join("%9.4f"%x for x in out)),flush=True)
c1=-37.2084
run([0,0,0,0],u-u.mean(),"symmetric cell, mean of w = 0"); run([0,0,0,0],o,"control: symmetric cell, mean of w not 0"); run([.3,0.,-.1,.05],u-u.mean(),"control: unequal site energies, mean 0")
m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; print("peak %d MB%s [%d s]"%(m," STOP" if m>280 else "",time.time()-t0))

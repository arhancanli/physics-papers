#!/usr/bin/env python3
# floating point, for the figures only: largest real part of the spectrum of L_xi over the Brillouin zone.   usage: zone.py DATA_H.npz DATA_S.npz OUT.npz
import sys,os,numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import stab
def top(o,K,pts):
    N=stab.modes(K); n=len(N); gx,gy=stab.cart(N,o.k); M=o.M(N,N,True); r=[]
    for x,y in pts:
        q=(gx+x)**2+(gy+y)**2; L=M.copy(); i=np.arange(2*n); L[i,i]-=np.r_[q,stab.D*q]; r.append(np.sort(np.linalg.eigvals(L).real)[-1])
    return np.array(r)
o=stab.Data(sys.argv[1]); n=14; H=[(i/(2*n),j/n*(i/(2*n))/np.sqrt(3)) for i in range(1,n+1) for j in range(0,n+1,1 if i>6 else 2)]; h=top(o,14,H)
P=[(.5,0.),(.5,.5/np.sqrt(3)),(.25,.1)]; print('17 shells: (1/2,0) %.5f, corner %.5f, (0.25,0.1) %.5f'%tuple(top(o,17,P)))
o=stab.Data(sys.argv[2]); X=np.linspace(0,.5,26); Y=np.linspace(0,1.5,61); S=[(x,y) for x in X for y in Y]; s=top(o,16,S)
np.savez(sys.argv[3],H=np.array(H),h=h,X=X,Y=Y,s=s.reshape(26,61)); q=np.hypot(*np.array(H).T)
print('hexagons, 14 shells: at (1/2,0) %.5f; largest value/|xi|^2 on the grid: %.4f; stripes: largest value/min(1,|xi|^2) on the grid %.4f'%(h[[i for i,z in enumerate(H) if z==(.5,0.)][0]],(h/q**2).max(),max(s[i*61+j]/min(1,x*x+y*y) for i,x in enumerate(X) for j,y in enumerate(Y) if x+y>0))); print('RESULT zone done')

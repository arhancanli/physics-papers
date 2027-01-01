# One phonon frequency W (units 2 pi T_c), floating point, no proof: coupling from the largest eigenvalue at T_c, then the zero-temperature equation by iteration.
# Printed: 2 max Delta(i w)/T_c. Limits known from the literature: 3.528 for weak coupling (W large), T_c/(W sqrt(lambda)) = 0.1827 for strong coupling (W -> 0).
import numpy as np
for W in (.025,.05,.1,.3,1,3,10,30):
    n=np.arange(int(max(300,40*W))); L=lambda v:2*W*W/(W*W+v*v); M=np.diag(np.cumsum(L(n*1.))-.5*L(0.))-.5*(L(n[:,None]-n)+L(n[:,None]+n+1.)); q=np.sqrt(n+.5); al=1/np.linalg.eigvalsh(-M/q[:,None]/q).max()
    st=min(.02,W/6); top=4 if W<.1 else 8; w=np.concatenate([np.arange(0,top,st),np.geomspace(top+.01,max(400,200*W),400)]); g=np.diff(w); w=(w[1:]+w[:-1])/2; a=L(w[:,None]-w); b=L(w[:,None]+w); d=np.full(len(w),.4)
    for it in range(4000):
        r=np.sqrt(w*w+d*d); e=.5*al*w*((a+b)@(g*d/r))/(w+.5*al*((a-b)@(g*w/r))); k=abs(e-d).max(); d=e
        if k<1e-9: break
    print('W %g: lambda %.4g, 2 max Delta/T_c %.3f, 1-Delta(0)/max Delta %.1e, T_c/(W sqrt(lambda)) %.4f'%(W,2*al,4*np.pi*d.max(),1-d[0]/d.max(),1/(2*np.pi*W*np.sqrt(2*al))))

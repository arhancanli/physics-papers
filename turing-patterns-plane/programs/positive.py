#!/usr/bin/env python3
# u > 0 and v > 0 (concentrations): lower bounds from a grid value minus a Lipschitz term minus the l1 radius.  usage: positive.py OUT.npz
import sys,numpy as np
Z=np.load(sys.argv[1]); n=1024; res=[]
for x in (Z['u'],Z['v']):
    F=np.zeros((n,n)); np.add.at(F,(Z['m'][:,0]%n,Z['m'][:,1]%n),x); f=np.fft.fft2(F).real; lip=(abs(x)*abs(Z['m']).sum(1)).sum()*np.pi/n*(1+1e-9)
    res.append((f.min()-lip-float(Z['r'])-1e-9,f.min(),f.max()))
print('u >= %.4f (grid %.4f..%.4f)  v >= %.4f (grid %.4f..%.4f)'%(*res[0],*res[1])); print('RESULT positive',"PASS" if min(res[0][0],res[1][0])>0 else 'FAIL')

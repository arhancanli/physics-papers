# Floating-point experiment (no proof): how fast 2000 random states of Q at 2140 ka come together for other parameter values. usage: variants.py K0 M PREFIX=NAME ...   (prefixes written by prepare1.py)
import sys, numpy as np
K0,M=int(sys.argv[1]),int(sys.argv[2]); h=1/M
def step(z,H,D,E1):   # one step with the label H; a change of sign of D inside the step is located by linear interpolation. returns z, D, H, mask, fraction of the step before the switch
    n=H[:,None]+(z-H[:,None])*eh; D1=n@m+E1; s=(D1<0)!=(H>.5); th=np.clip(D[s]/(D[s]-D1[s]+1e-300),0,1); n[s]+=(1-2*H[s])[:,None]*(1-np.exp(-lam*((1-th)*h)[:,None])); H=H.copy(); H[s]=1-H[s]; D1=n@m+E1; return n,D1,H,s,th
for a in sys.argv[3:]:
    pre,name=a.split('=',1); F=np.fromfile(pre+'.bin').reshape(-1,6); F=np.append(F[:,0],F[-1,1]); par=np.fromfile(pre+'.par'); lam,m=par[:3],par[3:6]; eh=np.exp(-lam*h); z=np.random.default_rng(1).random((2000,3)); sp={}; n=np.zeros(2000,int); D=z@m+F[(K0-2140)*M]; H=(D<0).astype(float)
    for i in range((K0-2140)*M,K0*M+1):
        t=K0-i*h
        if t in (1740,1440,1000,500,0): sp[t]=float('%.2g'%np.ptp(z,0).max())
        if i==K0*M: break
        z,D,H,s,th=step(z,H,D,F[i+1]); n+=s&(H>.5)&(t<=1000)
    print(name,': largest spread',sp,'number of onsets after 1000 ka',sorted(set(n.tolist())))
print('RESULT variants ok')

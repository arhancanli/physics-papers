# The certified F (program 1) against direct quadrature of the left side minus right side of (5.2), C and S multiples of 1, at the certified numbers. usage: python3 spot.py PATH_OF_inequality_1
import numpy as np, subprocess, sys
n=60; t=(np.arange(n)+.5)*2*np.pi/n; A,B=np.meshgrid(t,t,indexing='ij'); Z=np.stack([np.exp(1j*A).ravel(),np.exp(1j*B).ravel()]); Z=np.vstack([Z,1/(Z[0]*Z[1])])
vd=np.abs((Z[0]-Z[1])*(Z[1]-Z[2])*(Z[0]-Z[2]))**2; vd/=vd.sum(); T=Z.sum(0); rng=np.random.default_rng(4); a,b,mu,be=.7776,.0216,.00292,.5; w=9
for k in range(300):
    c=np.exp(rng.uniform(-4,2)); s=rng.uniform(0,6); sg=1 if k%2 else -1; C=c*(1 if sg==1 else np.exp(1j*np.pi/3)); u=1+C*Z; f=np.prod(abs(u)**2,0); W=vd*np.exp(be/3*s*T.real)
    X=c*c*np.sum(1/abs(u)**2,0); h=np.sum((C*Z/u).real,0); true=np.sum(W*f*(X-a*h+b+mu*(s*s-6)))-10*mu*abs(np.sum(W*f*T))
    lo=float(subprocess.run([sys.argv[1],'1','2','777600','21600','2920','.3','1']+[repr(float(v)) for v in (c,c,c,s,sg)],capture_output=True,text=True).stdout.split()[1])
    w=min(w,(true-lo)/(1+c*c)**3)
print("RESULT smallest (true-F)/scale over 300 points: %.3e"%w, "PASS" if w>=-1e-9 else "FAIL")

"""Upper bound for the integral I_3 of the paper = average over [0,pi]^3 of g(gamma), g(x)=x_+ sqrt((1+x)/(1-x)), PROGRAM A (exact counting; cos and square roots in Arb balls, rounded up).
[0,pi] is cut into n cells; on cell i cos q<=cos(pi i/n)<=c_i/2^b with integers c_i.  g is increasing, so I_3 <= n^-3 sum_s #{(i,j,k): c_i+c_j+c_k=s} g(s/(3 2^b)) + corner.  The numbers # come from exact integer convolutions.
Corner [0,D]^3, D=pi m/n, is taken out of the count: there g<=2^{1/2}(1-gamma)^{-1/2}, 1-gamma>=|q|^2(1-D^2/12)/6, int 1/|q| <= 3 pi D^2/4, density pi^-3."""
import numpy as np
from flint import arb, fmpq, ctx
ctx.prec=80
def run(n,b,m,flip=False):
    c=[int((arb.cos_pi_fmpq(fmpq(i+(1 if flip else 0),n))*2**b).upper().ceil().unique_fmpz()) for i in range(n)]
    off=2**b; h=np.zeros(2*off+1,dtype=np.int64); np.add.at(h,np.array(c)+off,1); hm=np.zeros_like(h); np.add.at(hm,np.array(c[:m])+off,1)
    H=np.convolve(np.convolve(h,h),h)-np.convolve(np.convolve(hm,hm),hm); assert H.min()>=0 and int(H.sum())==n**3-m**3
    tot=arb(0)
    for s in np.nonzero(H)[0]:
        x=arb(int(s)-3*off)/(3*off)
        if s>3*off: assert s<6*off; tot+=int(H[s])*x*((1+x)/(1-x)).sqrt()
    D=arb.pi()*m/n; corner=arb(12).sqrt()/(1-D*D/12).sqrt()*3*arb.pi()*D*D/4/arb.pi()**3; return tot/n**3+corner
v=run(20000,14,200); print("A: I_3 <=",v.str(8),"   lower control (cells rounded the other way, no corner term to add): value about",run(20000,14,200,True).str(6)); assert v<arb("0.3520"); print("RESULT INT A OK: I_3<0.3520")

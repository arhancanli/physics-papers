# Table 2 of the paper: the right side of (2.3) divided by (J/2) phi^2 L^(d-2), smallest value over nine phi in [pi/2, pi].  Floating point.
import numpy as np, sys
T={(2,.1):'.715 .765 .782 .790 .795 .797',(2,.5):'.414 .482 .514 .530 .542 .545',(2,1):'.177 .268 .313 .335 .352 .357',(2,2):'- - .029 .060 .083 .091',
   (3,.1):'.797 .840 .852 .855 .856 .856',(3,1):'.466 .523 .539 .543 .545 .545',(3,2):'.265 .331 .349 .354 .356 .356',(3,4):'- .059 .081 .087 .089 .089'}; bad=0   # printed in the paper
def ls(d,L,ph):
    k=2*np.pi*np.arange(L)/L; a=2-2*np.cos(k+ph/L); b=2-2*np.cos(k)
    return (a[:,None]+b[None]).ravel() if d==2 else (a[:,None,None]+b[None,:,None]+b[None,None]).ravel()
def coef(d,L,r,ph):   # lower bound of [E(ph)-E(0)]/(J ph^2 L^(d-2)/2), from (M)
    l=ls(d,L,ph); l1=l.min(); return (l1*L**d-2*np.sqrt(r)*np.sum(np.sqrt(l)*(1-np.sqrt(np.maximum(0,1-l1/l)))))/(ph**2*L**(d-2))
for d,Ls,rs,I in ((2,(4,8,16,32,128),(.1,.5,1,2),.642882),(3,(4,8,16,32,128),(.1,1,2,4),.455344)):
    for r in rs:
        b=[min(coef(d,L,r,p) for p in np.linspace(np.pi/2,np.pi,9)) for L in Ls]+[1-I*np.sqrt(r)]
        print("d=%d r=%.1f U/J=%.1f limit %.3f |"%(d,r,2*r,b[-1])," ".join("L=%d: %.3f"%(L,x) for L,x in zip(Ls,b)))
        bad+=sum(x>0 if s=='-' else abs(x-float(s))>.00051 for x,s in zip(b,T[d,r].split()))
print('RESULT all entries agree with Table 2' if not bad else 'FAILED: %d entries differ from Table 2'%bad); sys.exit(1 if bad else 0)

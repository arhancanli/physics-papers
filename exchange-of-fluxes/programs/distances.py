# the numbers after Theorem 1.2: from which distance do the bounds say something? Uses only the formulas printed in Theorems 1.1 and 1.2 and in Section 3.2.
# eta(R) = min over kappa < ln 2 of 2 A e^{-kappa R}(1-A^2 e^{-2 kappa R})^{-1/2}, A^2 = sqrt2/(5-4 cosh kappa); lambda = eta^2 (1-eta^2)^{-1/2}
from math import *
def eta(R):
    best=9
    for i in range(1,6931):
        k=i/10000
        if k>=log(2): break
        A2=sqrt(2)/(5-4*cosh(k)); x2=A2*exp(-2*k*R)
        if x2<.25: best=min(best,2*sqrt(x2/(1-x2)))
    return best
lam=lambda e:e*e/sqrt(1-e*e)
n=2; hops=lambda R:8*R+34                                  # four fluxes, about the shortest exchange
def transport(c,goal):                                     # the two orders differ by at least 1-4*(pi/4)*n*eps
    for R in range(12,200):
        if 1-pi*n*c*(hops(R)+2)*eta(R)>goal: return R
def real_time(c,spin):                                     # total error of one exchange below 1/8
    for R in range(12,200):
        e=eta(R); L=lam(e); l=hops(R); gF=1-n*L; g2=.3-(n+1)*L; b=(9,0)
        for j in range(1500):
            t=10**(j/150)
            if spin: s=t/20; err=l*((2/gF**2+3.5/gF**3)/s+((pi+pi**2/2)/g2**2+7*pi**2/4/g2**3)/t)+n*L*l*(2*s+t)/2; T=2*s+t
            else: err=l*(2/gF**2+7/gF**3)/t+n*L*l*t/2; T=t
            b=min(b,(err,T))
        if b[0]+pi/4*n*c*(l+2)*e<1/8: return R,b[1]
if __name__=="__main__":
    ok=eta(12)<=2.8e-3 and eta(20)<=1.4e-5; print("eta(12), eta(16), eta(20), eta(24):",*["%.2e"%eta(R) for R in (12,16,20,24)])
    # the constants 4.2 and 50 of the text
    for R in range(12,80):
        e=eta(R); L=lam(e); x2=(e/2)**2/(1+(e/2)**2); m1=2*e*(1/sqrt(1-x2)+1/(1-L)); nu=e/(.3-L); m2=pi*nu*(1+1/(.3-2*L))
        ok&=m1+6*e*e<=4.2*e and m1+m2+6*nu*nu<=50*e
    print("constants 4.2 and 50 hold for R = 12 to 79:",ok)
    r=[transport(4.2,.5),transport(4.2,.95),transport(50,.5),transport(50,.95)]; a,b=real_time(4.2,0),real_time(50,1)
    print("fermions, transport: orders differ by more than 1/2 and 0.95 from distance",2*r[0]+6,2*r[1]+6,"; real time from",2*a[0]+6,"with %.1e units of time per move"%a[1])
    print("spins,    transport: orders differ by more than 1/2 and 0.95 from distance",2*r[2]+6,2*r[3]+6,"; real time from",2*b[0]+6,"with %.1e units of time per hop"%b[1])
    ok&=[2*x+6 for x in r]==[40,48,48,56] and (2*a[0]+6,2*b[0]+6)==(42,50); print("RESULT distances:","AS IN THE PAPER" if ok else "DIFFERENT")

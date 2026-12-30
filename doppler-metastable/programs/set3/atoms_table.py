import sys,math;sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np
from exponent import qroot
h=6.62607015e-34;u=1.66053907e-27;hb=h/2/math.pi
def lnN(eps,th=.5):   # passage time to a+5b, Kramers integral with the exact exponent q(p)
    b=1/(2*eps);a=th*2*b+.5;X=a+5*b;n=60000;x=(np.arange(n)+.5)*X/n;w=X/n;c0=a*a+b*b;o=4/c0
    rp=1/((x+a)**2+b*b);rm=1/((x-a)**2+b*b);q=qroot(rp,rm,o);ph=np.cumsum(q)*w;D=4/3*(rp+rm)+o/3
    I=np.exp(ph-ph[-1]).sum()*w;m=4*(np.exp(-ph)/D).sum()*w
    return math.log(m*I/6)+ph[-1]+math.log(6/c0),math.log(m*I/6)+ph[-1],b
print("check against splitting (24.57, 29.92, 38.13):",[round(float(lnN(e)[0]),2) for e in(.05,.04,.03)])
s=.05
for n,m,l,G in [("Na 589",22.99,589.0,9.79e6),("Rb87 780",86.91,780.2,6.07e6),("Cs 852",132.9,852.1,5.23e6),("Li7 671",7.016,670.96,5.87e6),("Sr88 461",87.906,460.9,30.5e6),("Hg202 254",201.97,253.7,1.27e6),("Er 583",165.93,582.8,.19e6),("Yb174 556",173.94,555.8,.182e6),("Dy 626",163.93,626.1,.136e6),("He* 1083",4.0026,1083.3,1.62e6)]:
    M=m*u;k=2*math.pi/(l*1e-9);Ga=2*math.pi*G;eps=hb*k*k/M/Ga;r=lnN(eps);t=(r[1]-math.log(r[2]**2*Ga*s/2))/math.log(10)
    print(f"{n:10s} eps={eps:.4g} ln photons={r[0]:.5g} log10(t/s)={t:.4g} log10(t/yr)={t-7.499:.4g}")

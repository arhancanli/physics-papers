"""root of det(1-M) from two or three frequencies in the files of velocity.c; mode shape in log-spiral wave numbers"""
import numpy as np, sys, warnings
warnings.filterwarnings('ignore')  # spurious floating flags of the platform BLAS in det; results are finite
from math import pi
def rd(f):
    b=open(f,'rb').read(); n,D,t0,no=np.frombuffer(b,float,4); n=int(n); o=32; R=[]
    for k in range(int(no)):
        w=np.frombuffer(b,float,2,o); o+=16; R.append((complex(*w),np.frombuffer(b,complex,n*n,o).reshape(n,n))); o+=16*n*n
    return n,D,t0,R
def lgr(x,y):
    z=x+1j*np.asarray(y,float); s=0
    while z.real.flat[0]<14: s=s-np.log(abs(z)); z=z+1
    i=1/z; j=i*i; return s+((z-.5)*np.log(z)-z+.5*np.log(2*pi)+i*(1/12-j*(1/360-j*(1/1260-j*(1/1680-j/1188))))).real
K=lambda a: .5*np.exp(2*(lgr(1.25,.5*a)-lgr(1.75,.5*a)))
for f in sys.argv[1:]:
    n,D,t0,R=rd(f); d=[(o,np.linalg.det(m)) for o,m in R]
    (a,fa),(b,fb)=d[0],d[1]
    if len(d)>2:  # Newton form with second divided difference
        c,fc=d[2]; s1=(fb-fa)/(b-a); s2=((fc-fb)/(c-b)-s1)/(c-a); z=a-fa/s1
        for _ in range(20): z=a-(fa+s2*(z-a)*(z-b))/s1
    else: z=a-fa*(b-a)/(fb-fa)
    m=R[0][1]+(R[1][1]-R[0][1])*(z-a)/(b-a); U,s,V=np.linalg.svd(m); S=V[-1].conj(); st=.02; mm=int(pi/D/st); al=st*np.arange(-mm,mm+1); t=t0+D*np.arange(n)
    A=np.exp(-1j*np.outer(al,t))@S; e=K(al)*abs(A)**2; I=lambda l,h:e[(al>l+1e-9)&(al<h-1e-9)].sum()+.5*e[(abs(al-l)<1e-9)|(abs(al-h)<1e-9)].sum()
    print(f.split('/')[-1],'root %.9f %+.9fi'%(z.real,z.imag),'| leading/[2,12] %.6f [2,12]/all<=25 %.5f above25/[2,12] %.1e total leading %.6f peak %.2f edge S %.0e %.0e'%(I(-99,0)/I(2,12),I(2,12)/I(-99,25),I(25,99)/I(2,12),I(-99,0)/I(-99,99),al[e.argmax()],abs(S[0])/abs(S).max(),abs(S[-1])/abs(S).max()))

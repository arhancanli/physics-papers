# Program 2 for Proposition 2.4: integers with directed rounding (fixed point 2^-400) and interval logarithms (mpmath).  usage: constants_integer.py [control]
# Shares no code with constants_ball.py.  The numbers of closed walks come from a three-term recurrence (compared with the binomial sum), Watson's constant from
# the complete elliptic integral and the arithmetic-geometric mean, the integral in a_3 from lower sums with 30000 steps.
import sys, resource
from math import comb, isqrt
P=400; ONE=1<<P
fl=lambda a,b:a//b; ce=lambda a,b:-((-a)//b)
def sq(lo,hi): return isqrt(lo<<P), isqrt(hi<<P)+1                       # square root of an interval of fixed point numbers
def mul(x,y): return (x[0]*y[0])>>P, -((-(x[1]*y[1]))>>P)                 # positive intervals
def div(x,y): return fl(x[0]<<P,y[1]), ce(x[1]<<P,y[0])
def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[1],x[1]-y[0]
I=lambda n:(n*ONE,n*ONE); rt=lambda n:sq(n*ONE,n*ONE)
def agm(a,b):
    for _ in range(12): a,b=((a[0]+b[0])>>1,(a[1]+b[1]+1)>>1),sq(*[ (a[0]*b[0])>>P, -((-(a[1]*b[1]))>>P) ])
    return min(a[0],b[0]),max(a[1],b[1])                                    # agm lies between the two means
# pi by Machin with integer bounds
def atan_inv(n):
    s=0; t=ONE//n; k=0
    while t: s+=(-1)**k*(t//(2*k+1)); t//=n*n; k+=1
    return s-3*k,s+3*k
a5,a239=atan_inv(5),atan_inv(239); pi=(16*a5[0]-4*a239[1],16*a5[1]-4*a239[0])
s2,s3,s6=rt(2),rt(3),rt(6)
k=mul(sub(I(2),s3),sub(s3,s2)); k2=mul(k,k); kp=sq(*sub(I(1),k2)); K=div(pi,tuple(2*v for v in agm(I(1),kp)))      # K(k) = pi/(2 agm(1,k'))
f=sub(add(I(18),tuple(12*v for v in s2)),add(tuple(10*v for v in s3),tuple(7*v for v in s6)))
G=mul(mul(div(I(12),mul(pi,pi)),f),mul(K,K)); F=lambda v:v/ONE if abs(v)<ONE<<60 else None
print("Watson G in",F(G[0]),F(G[1]),"width",F(G[1]-G[0]))
N=6000; q0,q1=1,3; c=1; S=[0,0]; R=[0,0]; pw=1; four=1                     # q_n = sum_j C(n,j)^2 C(2j,j);  p_2n = C(2n,n) q_n/36^n;  a_n = C(2n,n)/4^n
for n in range(N):
    if n<60: assert q0==sum(comb(n,j)**2*comb(2*j,j) for j in range(n+1)) and c==comb(2*n,n)
    num=c*q0; S[0]+=((c*num)<<P)//(four*pw); S[1]+=((c*num)<<P)//(four*pw)+1; R[0]+=(num<<P)//pw; R[1]+=(num<<P)//pw+1
    # recurrence (n+2)^2 q_{n+2} = (10(n+1)^2+10(n+1)+3) q_{n+1} - 9 (n+1)^2 q_n
    m=n+1; q2,r=divmod((10*m*m+10*m+3)*q1-9*m*m*q0,(m+1)**2); assert r==0; q0,q1=q1,q2; c=c*2*(2*n+1)//(n+1); pw*=36; four*=4
aN=(c<<P)//four+1; tail=(aN*(G[1]-R[0])>>P)+1                               # 0 <= tail <= a_N * sum_{n>=N} p_2n
Y=div((S[0],S[1]+tail),s6); r12=sq(*rt(12)); nu=mul(r12,Y)
print("Y_3 in [%.9f, %.9f]   nu_3 in [%.9f, %.9f]"%(F(Y[0]),F(Y[1])+1e-12,F(nu[0]),F(nu[1])+1e-12))
hand=mul(r12,sq(*div(G,I(6)))); # a_3: the integral of nu/sqrt(1-x) exactly, the decreasing function 1/(1+kap ln(1/(1-x))) by its lower sum
from mpmath import iv, mpf, mp
iv.dps=30; mp.dps=30
kap=iv.sqrt(5)/(2*iv.sqrt(iv.sqrt(12))); s=mpf('0.1127'); M=30000; ds=iv.mpf(s)/M; lo=iv.mpf(0)
for i in range(1,M+1): lo+=ds/(1+kap*iv.log(1/(1-ds*i)))
nuU=iv.mpf(mpf(nu[1])/mpf(ONE))*iv.mpf([1,1+mpf(10)**-25]); a3=mpf((lo/2-nuU*(1-iv.sqrt(1-iv.mpf(s)))).a); print("a_3 >=",mp.nstr(a3,8),"(value at s = 0.1127)")
low=lambda x:mpf(x.a); H0=lambda g2:low(1/(1/iv.pi+iv.pi/(iv.mpf(g2)*iv.mpf(a3)))); Q=lambda x:iv.mpf(x)
# d = 2: lower bound of nu_2 = 6^(1/4) (1/2) sum a_n^3 by a partial sum in integers
c=1; four=1; T=0
for n in range(3000): T+=(c**3<<P)//four**3; c=c*2*(2*n+1)//(n+1); four*=4
nu2=mul(sq(*rt(6)),(T//2,T//2+1))[0]; print("nu_2 >= %.6f"%F(nu2))
st=[("nu_3 <= 0.87894",nu[1]*10**5<87894*ONE),("nu_3 >= 0.87889",nu[0]*10**5>87889*ONE),("bound by hand: 12^(1/4) (W/6)^(1/2) <= 0.9357",hand[1]*10**4<9357*ONE),
    ("a_3 >= 0.0034479",a3>Q("0.0034479").b),("nu_2 > 1.08",nu2*100>108*ONE)]
st+=[("H_0 >= %s at g^2 = %s"%(v,q),H0(q)>Q(v).b) for q,v in (("0.01","0.0000109"),("0.1","0.000109"),("1","0.001097"),("10","0.01093"),("100","0.10604"),("1000","0.8133"),("10000","2.442"))]
if len(sys.argv)>1: st=[("nu_3 <= 0.87889 (false)",nu[1]*10**5<87889*ONE),("a_3 >= 0.00346 (false)",a3>Q("0.00346").b),("H_0 >= 0.1061 at g^2 = 100 (false)",H0("100")>Q("0.1061").b)]
for t_,v in st: print("CERTIFIED" if v else "REFUSED",t_)
print("memory MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
ok=all(v for _,v in st); print("RESULT all statements certified" if ok else "RESULT statements refused: %d of %d"%(sum(not v for _,v in st),len(st))); sys.exit(0 if ok else 1)

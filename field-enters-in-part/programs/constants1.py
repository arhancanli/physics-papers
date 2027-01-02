# FIRST CERTIFICATE, in integers: W = sum_n C(2n,n)4^-n p_2n on Z^3, every rounding upward. Two ways for the return numbers a(n)=6^{2n}p_2n:
# direct sum (n<=80) and the three-term recurrence; then margin, constants of Lemma 8 (order). CONTROL: threshold exceeded for d=2
from math import comb,isqrt
from fractions import Fraction as F
N=600; a=[1,6]
for n in range(2,N):
    num=2*(2*n-1)*(10*n*n-10*n+3)*a[-1]-36*(n-1)*(2*n-1)*(2*n-3)*a[-2]; assert num%n**3==0; a.append(num//n**3)
assert all(a[n]==comb(2*n,n)*sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1)) for n in range(81))
S=10**40; up=lambda p,q:-((-p*S)//q)
lo=sum((comb(2*n,n)*a[n]*S)//(144**n) for n in range(N)); hi=sum(up(comb(2*n,n)*a[n],144**n) for n in range(N))
# tail: C(2n,n)/4^n<=(pi n)^-1/2, p_2n<=2(3pi/16n)^{3/2}: product <= (2/sqrt(pi))(3pi/16)^{3/2} n^-2 < 0.52 n^-2 ; sum_{n>=N} <= 0.52/(N-1)
import decimal; assert 4*F(3,16)**3*F(31416,10000)**2<F(52,100)**2     # square of the constant: 4/pi*(3pi/16)^3
W=F(hi,S)+F(52,100*(N-1)); r3=F(1732050808,10**9); tau=F(432,1000)
M=1/(2*W)-r3/6*W; K=2*tau-2*tau**2*W-r3/6*W
print('W in [%.6f, %.6f]; best margin >= %.5f; with tau=.432: >= %.5f'%(lo/S,float(W),float(M),float(K))); assert M>F(975,10**4) and K>F(97,1000)
# Lemma 8 constants, W'<=1.16, s=nu/100
W1=F(116,100); u=F(1517,1000)   # u>=sum p_2n (checked below)
us=F(sum(up(a[n],36**n) for n in range(N)),S)+2*F(91,100)/2*2/isqrt(N-1)*F(1,1)   # tail 0.91 n^-3/2 -> 1.82/sqrt(N-1)
print('sum p_2n <= %.4f (crude tail)'%float(us)); us=max(us,u)
g=W1/6; lam=g/200; r=2*tau/100*(1+2*lam); e1=2*tau*(lam*(1+r)+r)
q=F(isqrt(int((us/36+F(1,2000))*10**12))+1,10**6); drift=2*F(1,100)*(g*2*tau+F(1,2)*2*tau*q)
base=2*tau-2*tau**2*W1-r3/6*W1; left=base-e1-drift-F(12,1000); print('errors %.5f %.5f, rest %.5f, order >= %.5f'%(float(e1),float(drift),float(left),float(left/(4*tau)))); assert left/(4*tau)>F(4,100)
w2=sum(float(F(comb(2*n,n)**3,64**n)) for n in range(200)); print('CONTROL d=2 (sum grows like a logarithm): W2 to 200 terms %.3f, margin %.3f < 0'%(w2,1/(2*w2)-3**.5/6*w2)); assert 1/(2*w2)-3**.5/6*w2<.0975
print('RESULT: all passed')

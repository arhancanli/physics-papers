"""Exact rational arithmetic (fractions) for the hand counts: Lemma 4.1, Lemma 4.3, Theorems 3.1 and 3.2, the constants 7.4 and 9 of Section 5.
Square roots are avoided by squaring. A second program for these numbers is not needed: every line can be done by hand. usage: python3 arithmetic.py"""
from fractions import Fraction as F
import sys
ok=True
def check(name,c):
    global ok; ok&=bool(c); print(('holds   ' if c else 'FAILS   ')+name)
u=F(1,1000); xi=F(7,40)
m=F(1,2)-F(7,4)*xi-36*u-72*u*u*(1/xi-1); z=72/m+144*(1/xi-1)          # zeta/u^2 ; increases with u, so u=1/1000 is the worst case
check('Lemma 4.1: m > 0 and zeta <= 1137 u^2 (zeta/u^2 = %.2f)'%float(z),m>0 and z<=1137)
check('Corollary 4.2: 7/2 zeta/(1-zeta) <= 4000 u^2',F(7,2)*z/(1-z*u*u)<=4000)
own,ends,near=2,2*(6+F(5,2)),10*6
check('Lemma 4.3: 2 + 17 + 60 = 79',own+ends+near==79)
check('Lemma 4.3: 79*7 + (11/2)*12 <= 650',79*7+F(11,2)*12<=650)
check('Corollary 4.4: 4*(4250+650) = 19600 per contact area',4*(4250+650)==19600)
g=F(1,10)
check('Section 5: c >= sqrt(1-g^2) >= 199/200 - 1/19900',(F(199,200)-F(1,19900))**2<=1-g*g)
d=(1-(F(199,200)-F(1,19900)))/2
check('Section 5: mix factor sqrt((1+c)/2)+sqrt((1-c)/2) <= 1.0502',(1-d)<=F(9988,10000)**2 and d<=F(503,10000)**2 and F(9988,10000)+F(503,10000)<=F(10502,10000))
lam=F(1,10); r2=F(28285,10000); check('Section 5: 2 sqrt 2 <= 2.8285',8<=r2*r2)
# point p=0 and (pi,pi): 2*mix*(2 sqrt2 + 1.1 sqrt(lam)) <= 7.4, sqrt(lam) <= 0.3163
check('Section 5: 2*1.0502*(2.8285+1.1*0.3163) <= 7.4',lam<=F(3163,10000)**2 and 2*F(10502,10000)*(r2+F(11,10)*F(3163,10000))<=F(74,10))
check('Section 5: 1.02*7.4 <= 7.6 and 1.53*7.4^2/4 <= 21',F(102,100)*F(74,10)<=F(76,10) and F(153,100)*F(74,10)**2/4<=21)
check('Section 5: 9/(4*0.067) >= 32 and 21/32 + 7.6 <= 9',9/(4*F(67,1000))>=32 and F(21,32)+F(76,10)<=9)
# Theorem 3.2: with x=u/sqrt(g)<=1/100 and t=229x: 19600/229+12*229/32+19600*229 x^2/32 <= 190 (in units g x)
x=F(1,100); check('Theorem 3.2: 171.5 + 14.1 <= 190',F(19600,229)+F(12*229,32)+19600*229*x*x/32<=190)
# h: with q=g^(1/6)<=0.6813 for g<=1/10: 1/R^2<=q^2, 1.24 (1/q+1) q^3 = 1.24 q^2 (1+q)
q=F(6813,10000); check('Theorem 3.1: h <= 1/2 + 3.1 g^(1/3)',q**6>=F(1,10) and 1+F(124,100)*(1+q)<=F(31,10))
check('Lemma 6.2: (3/8) <= 0.6125^2, 2*0.6125/2 <= 0.62',F(3,8)<=F(6125,10000)**2)
check('example: 4a/(1+g) >= 0.198, 19600u^2/g <= 0.0088, 9/(0.3*10^6) = 0.00003',4*F(54,1000)/(1+F(9,100))>=F(198,1000) and 19600*F(1,5000)**2/F(9,100)<=F(88,10000) and F(9)/(F(3,10)*10**6)==F(3,100000))
print('ARITHMETIC PASSED' if ok else 'ARITHMETIC FAILED'); sys.exit(0 if ok else 1)

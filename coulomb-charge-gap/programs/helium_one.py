# Ionisation energy against electron affinity for helium: I_0 - A_0 >= 2187/512 - 38/9 > 0.049 (Proposition 2.1 of the paper).
# Exact rational arithmetic only; floating-point numbers are printed for reading.
# e(g) = lowest energy of -Lap_1/2 - Lap_2/2 - 1/|x_1| - 1/|x_2| + g/|x_1-x_2| for two electrons with spin; claim: e(1), e(3/2) >= -5/9.
from fractions import Fraction as F
from math import factorial as fa
# a radial function is a list of terms (coefficient, power, exponent): c r^k exp(-a r)
def inner(n,a,m,b):    # integral over 0 < r < s < infinity of r^n e^(-a r) s^m e^(-b s)
    return F(fa(n))/a**(n+1)*(F(fa(m))/b**(m+1)-sum(a**k/fa(k)*F(fa(m+k))/(a+b)**(m+k+1) for k in range(n+1)))
def pair(P,Q,l):       # int int P(r1) Q(r2) c_l(r1,r2)/(2l+1) r1^2 r2^2, where |x-y| = sum_l c_l(r1,r2) P_l(cos), c_l = r<^(l+2)/((2l+3) r>^(l+1)) - r<^l/((2l-1) r>^(l-1))
    t=F(0)
    for A,B in ((P,Q),(Q,P)):
        for c1,k1,a1 in A:
            for c2,k2,a2 in B: t+=c1*c2*(F(1,2*l+3)*inner(k1+l+4,a1,k2+1-l,a2)-F(1,2*l-1)*inner(k1+l+2,a1,k2+3-l,a2))
    return t/(2*l+1)
S=[(F(4),0,F(2))]                                       # (1s)^2, Z = 1
T=[(F(1,2),0,F(1)),(F(-1,2),1,F(1)),(F(1,8),2,F(1))]    # (2s)^2
P=[(F(1,24),2,F(1))]                                    # (2p)^2, radial part
M=[(F(1),0,F(3,2)),(F(-1,2),1,F(3,2))]                  # (1s)(2s) sqrt 2
N=[(F(1),1,F(3,2))]                                     # (1s)(2p) sqrt 6
norm=lambda X:sum(c*fa(k+2)/a**(k+3) for c,k,a in X); assert norm(S)==norm(T)==norm(P)==1 and norm(M)==0
a,yd,yx,x2,pd,px=pair(S,S,0),pair(S,T,0),2*pair(M,M,0),(2*pair(S,M,0))**2,pair(S,P,0),pair(N,N,1)/6
for n,v in (('1s1s',a),('1s2s direct',yd),('1s2s exchange',yx),('square of the off-diagonal element',x2),('1s2p direct',pd),('1s2p exchange',px)): print('VALUE %s = %s = %.8f'%(n,v,v))
ok=True; b=F(5,9)
for g in (F(1),F(3,2)):
    D=a*(yd+yx)-x2; m11,m22,m12s=-1+g*(yd+yx)/D,-F(5,8)+g*a/D,g*g*x2/(D*D)       # matrix of the lower bound for the singlet s-states
    tests={'singlet s, corner':m11+b,'singlet s, determinant':(m11+b)*(m22+b)-m12s,'triplet s':-F(5,8)+g/(yd-yx)+b,'singlet p':-F(5,8)+g/(pd+px)+b,'triplet p':-F(5,8)+g/(pd-px)+b}
    low=float(m11+m22)/2-(float(m11-m22)**2/4+float(m12s))**.5
    print('COUPLING g=%s: lowest singlet s level of the lower bound %.5f; all of these must be > 0: %s'%(g,low,', '.join('%s %.5f'%(k,v) for k,v in tests.items()))); ok&=all(v>0 for v in tests.values())
E2=-F(27,16)**2; I=-2-E2; A3=E2+6*b; A4=(E2+8*b)/2
print('BOUNDS I >= %s = %.5f, (E(2)-E(3))/1 <= %.5f, (E(2)-E(4))/2 <= %.5f'%(I,I,A3,A4)); r=I-max(A3,A4)
print('RESULT %s I_0-A_0 >= %s = %.6f'%('PASS' if ok and r==F(2187,512)-F(38,9) and r>F(49,1000) else 'FAIL',r,r))

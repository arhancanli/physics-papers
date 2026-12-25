# Prints the coordinates of Figure 1 (TikZ): Keldysh's exponent 2S(gamma) and the exponent 2 Xi(gamma) of the lower bound for the loss
# with the pair of Proposition 9.2. Floating point; the certified values are in logs/table_points.log and logs/certify_arb.log.
from math import *
S=lambda g: ((1+1/(2*g*g))*asinh(g)-sqrt(1+g*g)/(2*g))/(2*g)
def J(G,x): c=sqrt(1+(G*x)**2);a=asinh(G*x);return a/G,(c-1)/G**2,(x*c/2-a/(2*G))/G**2
def Xi(g):
    a=g*g/(2+(2.7-g/2)*g*g);b=1-g*g/25;x=1-a;i0,i1,i2=J(g,x);y=a*i0+i1;tau=(i0-(a*a*i0+2*a*i1+i2))/2
    return a*y+tau+a**3/(3*b)
def path(f,a,b,n): return ' '.join('(%.3f,%.5f)'%(a+(b-a)*i/n,2*f(a+(b-a)*i/n)) for i in range(n+1))
print('\\newcommand{\\KeldyshA}{'+path(S,.02,2.25,45)+'}'); print('\\newcommand{\\KeldyshB}{'+path(S,2.25,2.6,8)+'}'); print('\\newcommand{\\LowerBound}{'+path(Xi,.02,1.9,45)+'}')

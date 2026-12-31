# The lemma on concave functions (random and extremal), the exponents, the sizes of the error terms. Floating point and fractions; no proof.
import math, resource
import numpy as np
from fractions import Fraction as Q
bad=0
def test(name,ok,info=''):
    global bad
    bad+=not ok; print('test',name,'ok' if ok else 'FAIL',info)
def control(name,wrong_ok): print('CONTROL',name+':','ACCEPTED' if wrong_ok else 'refused')
rng=np.random.default_rng(20261231); x=np.linspace(0,1,2001); h=x[1]
# random concave non-increasing f near f0: smallest concave majorant of f0+noise, made non-increasing
def hull(y):
    s=[0]
    for i in range(1,len(y)):
        while len(s)>1 and (y[s[-1]]-y[s[-2]])*(i-s[-2])<=(y[i]-y[s[-2]])*(s[-1]-s[-2]): s.pop()
        s.append(i)
    return np.interp(x,x[s],y[s])
w=0
for k in range(400):
    M=rng.uniform(.3,3); c=rng.uniform(0,1); g=lambda t:c*t*t*(1-t/3)        # 0 <= g'' = 2c(1-t) <= 2c =: M0
    M0=2*c+1e-9; f0=-g(x); E0=10**rng.uniform(-5,-2.5)
    f=hull(f0+rng.uniform(-E0,E0,len(x))*(rng.random(len(x))<rng.uniform(.002,.2))); j=int(np.argmax(f)); f[:j]=f[j]
    E=np.abs(f-f0).max(); h0=2*math.sqrt(E/M0); s=-np.diff(f)/h; s0=2*c*x-c*x*x
    m=x[1:]+h0<=1; up=(s-s0[1:])[m]; lo=(s0[:-1]-s)[m]                     # one-sided slopes against s0 at both ends of the cell
    if m.any(): w=max(w,(max(up.max(),lo.max())-M0*h)/(2*math.sqrt(E*M0)))
test('lemma on 400 random concave functions: error/(2 sqrt(EM)) <= 1',w<=1,'largest %.3f'%w)
# extremal: f0=-M x^2/2; f = f0+E at the ends of an interval of length 2*h0/... , chord between them, f>=f0-E
M=1.; E=1e-3; h0=2*math.sqrt(E/M); A=.4; t=np.linspace(A,A+2*h0,40001)       # chord of f0+E over [A,A+2 h0]: lies E..-E around f0
ch=(-M*A*A/2+E)+(t-A)*(-M*(2*A+2*h0)/2); f0=-M*t*t/2; dev=np.abs(ch-f0).max(); r=(M*(A+h0)-M*A)/math.sqrt(E*M)
test('extremal example: |f-f0| <= E and error = 2 sqrt(EM) at the left end',dev<=E*(1+1e-9) and abs(r-2)<1e-9,'max/E=%.6f, constant %.6f'%(dev/E,r))
control('constant 1.9 in the lemma',r<=1.9)
# exponents
al=Q(1,33); lo=(1+al)/2
test('entropy window y^((1+alpha)/2) << t << 1: exponent at alpha=1/33',lo==Q(17,33))
test('heat window reaches below the interaction energy: (1+alpha)/2 > 1/2',lo>Q(1,2))
control('window for the first order in the entropy at one temperature ((1+alpha)/2 > 1)',lo>1)
test('steps: kappa >> y^(1/26), t >> y^(1/66)',Q(1,13)/2==Q(1,26) and al/2==Q(1,66))
control('a step kappa with kappa^2 << y and kappa^2 >> y^(1/13) (free value not subtracted)',Q(1,13)>1)
test('Huang-Yang error: rho^(7/3+1/120)/rho^2 * rho^(1/3) = rho^(2/3) y^(1/40)',Q(7,3)+Q(1,120)-2+Q(1,3)==Q(2,3)+Q(1,120) and 3*Q(1,120)==Q(1,40))
for Y in (1e-6,1e-9,1e-12): 
    y=Y**(1/3); print('NUMBERS rho a^3=%.0e: y^(1/13)=%.2f y^(1/33)=%.2f, y^(17/33)/t at t=.1: %.3f'%(Y,y**(1/13),y**(1/33),y**(17/33)/.1))
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
print('RESULT ok' if not bad else 'RESULT FAILED')

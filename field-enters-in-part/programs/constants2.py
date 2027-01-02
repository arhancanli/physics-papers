# SECOND CERTIFICATE, written from the statement of Theorem C and not from the first program. Rational arithmetic; one input from the literature:
# sum_n p_2n on Z^3 = sqrt(6)/(32 pi^3) Gamma(1/24)Gamma(5/24)Gamma(7/24)Gamma(11/24) (Watson 1939), here with 60 digits and a margin of 1e-40.
# W = sum_n a_n p_2n, a_n = C(2n,n)/4^n. Since a_n decreases, the tail from N on is at most a_N (G - sum_{n<N} p_2n). No bound on a single p_2n is used.
from fractions import Fraction as Q
from math import comb
import mpmath as mp
mp.mp.dps=60; g=lambda k:mp.gamma(mp.mpf(k)/24); G=Q(str(mp.sqrt(6)/(32*mp.pi**3)*g(1)*g(5)*g(7)*g(11)))+Q(1,10**40)
N=260; p=[Q(comb(2*n,n)*sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1)),36**n) for n in range(N)]; S=Q(0); lo=Q(0)
D=10**50; dn=lambda x:Q((x.numerator*D)//x.denominator,D)
for n in range(N): S+=dn(p[n]); lo+=dn(Q(comb(2*n,n),4**n)*p[n])
assert G>S; hi=lo+Q(N,D)+Q(comb(2*N,N),4**N)*(G-S); print('sum p_2n = %.10f; W in [%.6f, %.6f]'%(G,lo,hi)); assert hi<Q(116,100)
r3l,r3=Q(17320508,10**7),Q(17320509,10**7); assert r3l**2<3<r3**2
best=1/(2*hi)-r3/6*hi; print('best margin 1/(2W) - sqrt(3) W/6 >= %.5f'%best); assert best>Q(975,10**4)
# Lemma order: tau=.432, s=nu/100, nu<=1, W'<=1.16 on the torus; energy excess <= 1.2e-4 nu per site
tau,Wp,s=Q(432,1000),Q(116,100),Q(1,100); gam=Wp/6; lam=s*gam/2; el=1+lam+lam**2; R1=2*tau*s*el       # |R-1|<=(2 tau/nu) s e^lam
e1=2*tau*(lam*(1+R1)+R1); G2=G/36+Q(1,2000); rt=Q(207,1000); assert rt**2>G2
e2=2*s*(gam*2*tau+Q(1,2)*2*tau*rt); rest=2*tau-2*tau**2*Wp-r3/6*Wp-e1-e2-Q(12,1000); order=rest/(4*tau)
print('errors %.5f + %.5f; rest %.5f; order on the scale nu^(-1/2) >= %.5f'%(e1,e2,rest,order)); assert order>Q(4,100)
# holes: cut at pi/(2l). 0.771 tau_L (log 2l+1) <= 0.02, |D_l|^2>=8/pi^2, equal points 1/(2l), l>=420
pi=Q(355,113); assert pi>Q(str(mp.pi)); K=Q(34641017,10**7)+6; assert Q(34641017,10**7)**2>12                # K_v<=sqrt(12)+6
c=Q(242,100); assert c**2>=K*pi**2/16; assert c/Q(314159,100000)<=Q(771,1000); assert 2*2*c/Q(314159,100000)/4<=Q(771,1000)   # 2/q term with l<=L/4
h=8/pi**2*Q(2,100); l=420; d=(h-Q(1,2*l))*Q(l,l-1); print('holes: mean over different points >= %.5f'%d); assert d>Q(15,1000); assert Q(3,10)*Q(771,1000)*Q(86,1000)<=Q(2,100)
# pairs: eta = eps^2/6 + tau_L[0.771 log(pi l/(2 eps)) + 0.605/eps], l<=L/4; eps^2=6e-5; order >= 0.04-eta-1/l-l^(-1/2)-2 sqrt(2 eta)
eps=mp.sqrt(mp.mpf(6)/10**5); off=(mp.mpf('0.771')*mp.log(mp.pi/(2*eps))+mp.mpf('0.605')/eps)/mp.mpf('0.771'); coef=mp.mpf(10)**-5/(mp.mpf('0.771')*mp.mpf('0.3'))
print('pairs: condition log l + %.1f <= %.3e/(nu log(9/nu))'%(off,coef)); assert off<107 and coef>4.3e-5
eta=mp.mpf(2)/10**5; l=10**5; a=mp.mpf('0.04')-eta-mp.mpf(1)/l-mp.mpf(l)**-.5-2*mp.sqrt(2*eta); dif=a**2-mp.mpf(1)/l; print('pairs: amplitude >= %.5f, square minus equal points >= %.2e'%(a,dif)); assert dif>4e-4
# tau_L <= 0.3 nu log(9/nu): zero momentum .01, axes pi/2*sqrt(nu)/L <= .158 nu, rest pi/16 nu log(1+8/nu)
assert all(mp.mpf('.01')+mp.mpf('.158')+mp.pi/16*mp.log(1+8/x)<mp.mpf('.3')*mp.log(9/x) for x in [mp.mpf(10)**(-mp.mpf(k)/20) for k in range(0,300)]); assert mp.log(9)*(mp.mpf('.3')-mp.pi/16)>mp.mpf('.168')
# CONTROLS that must fail: two dimensions (return sum diverges: partial sums already kill the margin); tau too large; errors with s=nu/10
w2=sum(mp.mpf(comb(2*n,n))**3/mp.mpf(64)**n for n in range(400)); m2=1/(2*w2)-mp.sqrt(6)/8*w2; print('CONTROL two dimensions, margin with the first 400 terms %.3f < 0'%m2); assert m2<0
t=Q(9,10); print('CONTROL tau = .9: %.3f < 0; CONTROL s = nu/10: %.3f < 0'%(2*t-2*t*t*hi-r3/6*hi,2*tau-2*tau**2*Wp-r3/6*Wp-10*(e1+e2))); assert 2*t-2*t*t*hi-r3/6*hi<0 and 2*tau-2*tau**2*Wp-r3/6*Wp-10*(e1+e2)<0
# ESTIMATE of the range, C_1=.17 floating point (cells.py)
def solve(f,y,a=mp.mpf(10)**-25,b=mp.mpf('.5')):
    for _ in range(200): m=mp.sqrt(a*b); a,b=(m,b) if f(m)<y else (a,m)
    return a
C1=mp.mpf('.17'); nl=lambda x:x*mp.log(9/x)
for name,y in (('holes',mp.mpf('.086')/(mp.log(840)+1)),('pairs',coef/(mp.log(10**5)+off))):
    nu=solve(nl,y); H=solve(nl,nu/(8400*C1)); g2=solve(lambda x:2*x*(C1*mp.log(9/(2*C1*x))+C1),H); print('ESTIMATE %s: nu %.2e, field H %.1e, coupling g^2 below %.1e for flux H/2 <= b'%(name,nu,H,g2))
g2=mp.mpf('1.9e-5'); h=mp.mpf('.0345'); H1=g2*C1*(mp.log(9/(2*C1*g2))+1); q1=C1*nl(H1); q2=min(mp.mpf(k)/1000*h*(h-mp.mpf(k)/2000*h)-g2*h*h for k in (1000,)); print('ESTIMATE g^2 = 1.9e-5, doping 1/2: flux is in from H = %.1e; q(H1) <= %.1e, q(h) >= %.1e, mean moment between >= %.4f'%(H1,q1,q2,(q2-q1)/h))
# from which field on is the proved length larger than the mean distance a_v=(2 pi/H)^(1/2) of the flux quanta
def lmax(H,pair): n=nl(8400*C1*nl(H)); return coef/n-off if pair else mp.mpf('.086')/n-1-mp.log(2)        # log of the length
for name,pair in (('holes',0),('pairs',1)):
    a,b=mp.mpf(10)**-20,mp.mpf(10)**-7
    for _ in range(200):
        m=mp.sqrt(a*b); a,b=(m,b) if lmax(m,pair)>mp.log(2*mp.pi/m)/2 else (a,m)
    g2=solve(lambda x:2*x*(C1*mp.log(9/(2*C1*x))+C1),a); print('ESTIMATE %s: the length exceeds a_v for H below %.1e (a_v = %.0f sites), flux H/2 <= b if g^2 is below %.1e; at H/3 the length is 10^%.1f sites, a_v 10^%.1f'%(name,a,mp.sqrt(2*mp.pi/a),g2,lmax(a/3,pair)/mp.log(10),mp.log10(mp.sqrt(6*mp.pi/a))))
print('RESULT: all passed')

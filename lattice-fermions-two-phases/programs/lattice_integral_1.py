# Certificate, program 1 (ball arithmetic, needs python-flint).
# W = int d^4p/(2pi)^4 1/(1-gamma) = int_0^inf (e^{-t/4} I_0(t/4))^4 dt, ball arithmetic; tail with g(x)<= c/sqrt(x)+e^{-0.45x}
from flint import acb, arb, ctx
ctx.prec=80
f=lambda t,_: ((-t/4).exp()*(t/4).bessel_i(0))**4
s=arb(0); a=0
for b in (1,4,16,64,256,1024,4096): s+=acb.integral(f,a,b).real; a=b
c=(arb(6)/(11*arb.pi())).sqrt()   # (1/pi)*(1/2)*sqrt(24 pi/(11 x)) = sqrt(6/(11 pi x))
x=arb(1024); tail=4*((c/x.sqrt()+(-arb(45)/100*x).exp())*x.sqrt())**4/x
W=s+tail; print('int to 4096',s,'tail <=',tail.upper()); print('RESULT program 1 W <',W.upper(),'PASS' if W<arb('1.24') else 'FAIL')
print('control: W < 1.239 is certified:',bool(W<arb('1.239')),' (must be False)')

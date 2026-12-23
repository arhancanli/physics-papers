# The same conditions in ball arithmetic (Arb), written from the text of the paper, not from the other two programs.
# With the word control: too weak couplings; then the output is REFUSED and the exit status 1.
# Conditions are evaluated at the corners AND at sample points inside the allowed region (tests the monotonicity claim), and scanned outside it.
import sys
from flint import arb, ctx
ctx.prec=160
A=lambda x: arb(str(x)) if not isinstance(x,arb) else x
E=lambda x: x.exp(); pi=arb.pi(); e1=arb(1).exp()
sure=lambda c: bool(c)            # arb comparison is True only if certain
def gap(M,lam,u,s,mu,a,k='0.999',C=100,want=False):
    """all weights from the formulas of Sections 6.4 to 6.6 at one point (M,lam,u,s)"""
    M,lam,u,s,mu,a,k=map(A,(M,lam,u,s,mu,a,k))
    if not sure(k*k*(1+24*u)+k*(1+4*u)/(2*lam)<=1): return None
    R=M/(2*pi**2*s); Rp=1/(36*u*s) if u!=0 else None
    if not (sure(R>1) and sure(s>=2)): return None
    if Rp is not None and not sure(Rp>1): return None
    eY=e1/(R-1); eX=e1/(Rp-1) if Rp is not None else arb(0); eN=E(-pi**2*s*lam/M+2*pi**2*s/M)
    t=A(C)/lam
    if not sure(t<1): return None
    beta=(s/2).exp()/((k*s).cosh()).sqrt()
    pw=lambda x,p: E(p*x.log()) if sure(x>0) else arb(0)
    b=lambda n: E(t*n*beta.log())
    Y=pw(eY,1-t)*E(t*arb(2).log())*b(4); X=(pw(eX,1-t)*E(t*arb(2).log())*b(6)); N=pw(eN,1-t)*b(4)
    D=2*E(t*(-k*(k*s).tanh()*lam+s*k*(1+4*u)/2+s/2))*b(12)
    g0=a.exp()*(1+a/3)**2
    rhs=lambda Z: 4*(Y+N)*(g0*(1+Z))**5+2*X*(g0*(1+Z))**6+13*D*(g0*(1+Z))**17
    Z=arb(0)
    for _ in range(80):
        Z=arb(rhs(Z).upper())
        if not sure(Z<1): return None
    Z=Z*(1+A('1e-9'))+A('1e-30')
    if not sure(rhs(Z)<=Z): return None
    q=E(-s*(1-A('0.625')/lam))
    r=mu.exp()*(q*g0+Z)*3/a
    return r
ok=True
if 'control' in sys.argv[1:]:
    r=[gap('1e5','2e4','5e-7','6.2',A('6.2')/4,'0.15'),gap('2e6','4e5','1e-5','6.2',A('6.2')/4,'0.15'),gap('2e6','4e5','5e-7','6.2','3.1','0.15')]
    refused=all(x is None or not sure(x<1) for x in r); print('REFUSED' if refused else 'NOT REFUSED'); raise SystemExit(1 if refused else 0)
def T(name,c,*v):
    global ok; ok&=bool(c); print('ok  ' if c else 'BAD ',name,*v)
f=lambda r: 'none' if r is None else f'{float(r.mid()):.4f}'
# (i): region M>=2e6, x=M/lam<=5, u<=5e-7, s=6.2, mu=s/4
w=[];
for M in ['2e6','3e6','1e7','1e9','1e12']:
    for x in ['5','4','1','0.01','1e-4']:
        for u in ['5e-7','1e-7','0']:
            w.append(gap(M,A(M)/A(x),A(u),'6.2',A('6.2')/4,'0.15'))
T('(i) corner and 74 inner points <1; largest',all(r is not None and sure(r<1) for r in w),f(w[0]),f(max(w,key=lambda r: float(r.mid()))))
w=[gap(M,A(M)/A(x),A(u),'8.2','4.1','0.2') for M in ['1e8','1e10'] for x in ['5','1','0.01'] for u in ['1e-8','0']]
T('(ii) <1; largest',all(r is not None and sure(r<1) for r in w),f(w[0]),f(max(w,key=lambda r: float(r.mid()))))
w=[]; n=0
for lam in ['3e5','1e6','1e8']:
    for e2 in ['0.25','0.1','0.03','0.01','0.005','0.0034','1e-3','1e-4','1e-5']:
        l=A(lam); M=(A(e2)*l)**2          # M = e^2 J, lam = sqrt J/e -> M = e^4 lam^2
        if not sure(M>=A('1e6')): continue
        x=M/l; s=max([A(5),A('1.2')*x],key=lambda z: float(z.mid()))
        for u0 in ['1e-7','0']: n+=1; w.append(gap(M,l,A(u0)/s,s,1,'0.2'))
T(f'(iii) <1 at {n} points; largest',all(r is not None and sure(r<1) for r in w),f(max(w,key=lambda r: float(r.mid()) if r is not None else 99)))
print('-- must fail (controls): M=1e5:',f(gap('1e5','2e4','5e-7','6.2',A('6.2')/4,'0.15')),' M/lam=12:',f(gap('2e6',A('2e6')/12,'5e-7','6.2',A('6.2')/4,'0.15')),' u=1e-5:',f(gap('2e6','4e5','1e-5','6.2',A('6.2')/4,'0.15')),' mu=s/2 at M=2e6:',f(gap('2e6','4e5','5e-7','6.2','3.1','0.15')))
T('controls refused',all(r is None or not sure(r<1) for r in [gap('1e5','2e4','5e-7','6.2',A('6.2')/4,'0.15'),gap('2e6',A('2e6')/12,'5e-7','6.2',A('6.2')/4,'0.15'),gap('2e6','4e5','1e-5','6.2',A('6.2')/4,'0.15'),gap('2e6','4e5','5e-7','6.2','3.1','0.15')]))
# how small may M be with this proof? (gap>=m/4, x<=5, u=0)
best=None
for M in [2e6,1.5e6,1.2e6,1e6,8e5,6e5,4e5]:
    hit=None
    for s in [5.6,5.9,6.2,6.6,7,7.5]:
        for a in ['0.1','0.15','0.2','0.25']:
            r=gap(M,A(M)/5,'0',s,A(s)/4,a)
            if r is not None and sure(r<1): hit=(s,a,f(r))
    print('   proof reaches M=',M,'x=5,u=0:',hit)
# Theorem 1.2
a=A('0.3'); sg=A('3.5'); g0=a.exp()*(1+a/3)**2; w=(sg/1300).exp()-1; Z=arb(0)
for _ in range(80): Z=arb((6*w*(g0*(1+Z))**2).upper())
Z=Z*(1+A('1e-9')); T('Theorem 1.2: item sum',sure(6*w*(g0*(1+Z))**2<=Z),f(Z)); r=((-sg).exp()*g0+Z)*3/a; T('Theorem 1.2: polymer sum <=1',sure(r<=1),f(r))
C1=lambda j: 512*(a/sg)*((arb(1)/2).exp()*1300*j)**4      # Pi_rot/kappa^2 = C1*U'
T('C1(1e-4)<=0.1, x<=0.4',sure(C1(A('1e-4'))<=A('0.1')) and sure((arb(1)/2).exp()*1300*A('1e-4')<=A('0.4')),f(C1(A('1e-4'))))
g=1/(1-C1(A('1e-4'))).sqrt(); T('Delta/kappa<=1.06 and N Delta<=5',sure(g<=A('1.06')) and sure(A('1.06')*arb(2).sqrt()*pi<=5),f(g),f(A('1.06')*arb(2).sqrt()*pi))
c=C1(arb(1))*A('8e-16'); T('general: x<=0.4 at U\'/5400, e^2 J^4<=8e-16 U\'^3 -> Delta<=2kappa',sure((arb(1)/2).exp()*1300/5400<=A('0.4')) and sure(1/(1-c).sqrt()<=2),f(1/(1-c).sqrt()))
T('m^4 x^m decreasing from m=4 at x=0.4',sure(A('0.4')*(A(5)/4)**4<1))
# Corollary
e4=A('1e-5'); T('corollary: window 2e6/e^2 < 25/e^6 nonempty; 4e-6 e^2 <= 1e-4 e^2/24; e^2 U\'<=1',sure(2*A('1e6')*e4<25) and sure(A('4e-6')<=A('1e-4')/24) and sure(e4*(arb(1)/24+A('5e-7'))<=1))
em=(A(5)/A('2e6').sqrt()).sqrt(); print('   (i) forces e <= (5/sqrt(2e6))^(1/2) =',f(em),'; mass e sqrt J >=',f(A('2e6').sqrt()),'inverse lattice spacings; largest lattice momentum sqrt(12)=3.46')
T('U/J in (i) <= 1e-13',sure(A('5e-7')*A('1.25e-5')/A('2e6')<=A('1e-13')))
print('RESULT constants_ball','PASS' if ok else 'FAIL'); raise SystemExit(0 if ok else 1)

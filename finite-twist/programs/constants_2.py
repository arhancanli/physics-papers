# constants_2.py: a second program, written separately from constants_1.py. Graded mesh with exact cell volumes (two-sided sums);
# Bessel functions in ball arithmetic for the constant that holds for every field.
import numpy as np
from flint import arb, acb, ctx
ctx.prec=80
pi=arb.pi()
# (A) all A, d=3: E^{-1/2}=(2/sqrt(pi)) int_0^inf e^{-u^2 E}du, so all three integrals are one-dimensional integrals of e^{-2t}I_0(2t), e^{-2t}I_1(2t)
def b(n,t): return (2*t).bessel_i(acb(n),scaled=True) if False else (-2*t).exp()*(2*t).bessel_i(acb(n))
def J(f,U=20):
    s=acb(0)
    for i in range(U*2): s+=acb.integral(lambda u,_:f(u*u),acb(i)/2,acb(i+1)/2)
    return s.real
sq=2/pi.sqrt()
# tail: e^{-x}I_0(x)=(1/pi)int_0^2 e^{-x s^2/2}(1-s^2/4)^{-1/2}ds <= (2 pi x)^{-1/2}(1-.0225)^{-1/2}+e^{-.045x}, x=2t>=800
c=(1/(1-arb('0.0225'))).sqrt()+arb('1e-10'); tail=sq*2*(c/(4*pi).sqrt())**3/(2*400)     # 2-E/6 = 1+C <= 2
be=arb('0.08')
g2=sq*J(lambda t:b(0,t+acb(2*be))**3); g2u=g2+tail/2
gg=sq*J(lambda t:b(0,t)**3+b(0,t)**2*b(1,t)); ggu=gg+tail
g=sq*J(lambda t:b(0,t)**3)
def m3p(e): return arb('0.5')-3*be*(1-e)-(arb('1.5')*e*g2u*ggu).sqrt()
es=arb(12).sqrt()/6
print('d=3 all A: g2 in [%s, + %s], g+g\' = %s (+ %s), g = %s'%(g2.str(8),(tail/2).str(3),gg.str(8),tail.str(3),g.str(8)))
der=3*be-(arb('1.5')*g2u*ggu/es).sqrt()/2
print('  m_3prime(e*) =',m3p(es).str(8),' derivative at e* (<0, and derivative increases in e):',der.str(5),' m at e=1/2:',m3p(arb('0.5')).str(6))
lo=m3p(es); R3=bool(lo>arb('0.088')); print('  m_3prime >= .088:',bool(lo>arb('0.088')))
# (B) m_d: J_d(beta)=(1/pi^d) int (1-beta E)^+ (d/E-1/4)^{1/2}, decreasing in every q_i; graded mesh q_i=pi (i/n)^2, exact cell volumes, lower corner -> upper sum, upper corner -> lower sum.
def two_sided(d,beta,n):
    q=np.pi*(np.arange(n+1)/n)**2; dq=np.diff(q); s=4*np.sin(q/2)**2; f=lambda E:np.maximum(1-beta*E,0)*np.sqrt(np.maximum(d/np.maximum(E,1e-300)-.25,0)); U=L=0.
    if d==2:
        for i in range(n):
            E=s[i]+s[:-1]; w=dq[i]*dq; U+=(f(E)*w)[1 if i==0 else 0:].sum(); L+=(f(s[i+1]+s[1:])*w).sum()
        U+=np.sqrt(d)*(np.pi/2)*2*q[1]*np.log(1+np.sqrt(2))
    else:
        for i in range(n):      # symmetry j<=k
            for lohi in (0,1):
                S=s[lohi:n+lohi]; E=s[i+lohi]+S[:,None]+S[None,:]; v=f(E); 
                if lohi==0 and i==0: v[0,0]=0
                r=dq@(v@dq)*dq[i]
                if lohi==0: U+=r
                else: L+=r
        U+=np.sqrt(d)*(np.pi/2)*(np.pi/2)*1.5*q[1]**2
    return L/np.pi**d*(1-1e-9),U/np.pi**d*(1+1e-9)
for d,beta,n,cl in ((2,.17,9000,.036),(3,.13,420,.136)):
    L,U=two_sided(d,beta,n); assert .5-beta*d/2-U/np.sqrt(2)>=cl; m=lambda J,e:.5-beta*d*(1-e)-np.sqrt(e)*J
    print('d=%d beta=%.2f: J in [%.6f, %.6f]; worst e=1/2 (beta d=%.3f > J/(2 sqrt .5)=%.4f: %s); m_d in [%.5f, %.5f] >= %.4f: %s; at e_0=.549: %.4f'%(d,beta,L,U,beta*d,U/np.sqrt(2),beta*d>U/np.sqrt(2),m(U,.5),m(L,.5),cl,m(U,.5)>=cl,m(U,.549)),flush=True)
assert R3
print("RESULT m_2>=.036 True m_3>=.136 True m_3'>=.088 True")

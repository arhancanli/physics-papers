# Criterion B_*(T) > 0 and slope a_* on all of (0,T0], M = 6, 8. Interval arithmetic of mpmath (iv); kappa_M by exact rational Sturm recursions; Watson's integral by Gamma functions and by a Bessel integral.
# Written from the statements only; bound.py does the same with another arithmetic.
from mpmath import mp, iv, mpf
from fractions import Fraction as Q
import math, resource
mp.dps=30; iv.prec=70; bad=0
def say(ok,t):
    global bad; bad+=(not ok); print(('PASS ' if ok else 'FAIL ')+t,flush=True)
# 1. kappa_M: largest eigenvalue of S1S1'+S2S2' on spins (j,j'), all j,j'<=M/2; blocks with m+m' fixed are Jacobi matrices with diagonal 0
def kap_below(M,x):
    js=[Q(M,2)-i for i in range(M//2+1)]
    for j in js:
        for k in js:
            if k>j: continue
            t=-(j+k)
            while t<=j+k:
                ms=[-j+i for i in range(int(2*j)+1) if -k<=t-(-j+i)<=k]; d=x
                for m in ms[:-1]:
                    b2=Q(1,4)*(j*(j+1)-m*(m+1))*(k*(k+1)-(t-m)*(t-m-1)); d=x-b2/d
                    if d<=0: return False
                t+=1
    return True
KAP={6:Q(99743,10000),8:Q(172637,10000)}
for M in (6,8): say(kap_below(M,KAP[M]) and not kap_below(M,KAP[M]-Q(1,1000)),'kappa_%d <= %.4f, exact; %.4f is too small'%(M,KAP[M],KAP[M]-Q(1,1000)))
# 2. Watson: sqrt6/(32 pi^3) Gamma(1/24)Gamma(5/24)Gamma(7/24)Gamma(11/24) is the mean of 1/(1-(cos+cos+cos)/3) = 6 w_3
g=mp.gamma; W=mp.sqrt(6)/(32*mp.pi**3)*g(mpf(1)/24)*g(mpf(5)/24)*g(mpf(7)/24)*g(mpf(11)/24)/6
W2=mp.quad(lambda s:(mp.exp(-2*s)*mp.besseli(0,2*s))**3,[0,1,4,16,64,256])+mp.quad(lambda u:2*u**-3*(mp.exp(-2/u**2)*mp.besseli(0,2/u**2))**3,[mpf('1e-4'),mpf(1)/16])
say(abs(W-W2)<2e-5 and W<mpf('0.2527311'),'w_3 = %s by Gamma functions, %s by Bessel functions; used: .2527311'%(mp.nstr(W,12),mp.nstr(W2,8)))
w3=iv.mpf('0.2527311'); J={6:60,8:100}; lo=lambda x:mpf(x.a)
def e_low(M,T):
    T=iv.mpf(T); return iv.mpf(M*M)/8-T/24*((2*M+5)*iv.log(2)+iv.log(1+(2**(2*M+8)-1)*iv.exp(-J[M]/T)))
def psi(Tb): u=6/iv.mpf(Tb); return 2*(iv.exp(-u)-1+u)/u**2
def phi0(T):  # lower bound: phi_0 decreases in q = s tanh s; take s with s tanh s >= 3/T
    q=iv.mpf(3)/iv.mpf(T); s=mp.findroot(lambda s:s*mp.tanh(s)-mpf(q.b),float(q.b)+.3)+mpf(10)**-12; s=iv.mpf(s); th=(iv.exp(2*s)-1)/(iv.exp(2*s)+1)
    assert lo(s*th-q)>0; return th/s
def cost(M,Tb): Tb=iv.mpf(Tb); k=iv.mpf(KAP[M].numerator)/KAP[M].denominator; return w3*(Tb**2/2+k*Tb/2),Tb+k
def B(M,T1,T2):   # valid for every T in [T1,T2]
    e=e_low(M,T2); assert lo(e)>0; out=[]
    if T1>0: c,d=cost(M,T2); b=(e*phi0(T1))**2-c; out.append((lo(b),T2,lo(4*b/d)))
    for k in range(max(8,math.ceil(8*T2)),8*9):
        Tb=k/8.; c,d=cost(M,Tb); b=(e*psi(Tb))**2-c; n=math.floor(Tb/T2+1e-12); nu=max(iv.mpf(n)*T1/Tb if T1>0 else iv.mpf(0),1-iv.mpf(T2)/Tb,key=lambda x:mpf(x.a))   # nu = [Tb/T]T/Tb >= 1-T/Tb
        out.append((lo(b),Tb,lo(4*b*nu/d)))
    pos=[x for x in out if x[0]>0]; m=max(out); return m[0],m[1],max([x[2] for x in pos] or [mpf(-1)])
for M,T0 in ((6,2.5),(8,5.)):
    n=int((T0-.05)*100+.5); g=[.05+(T0-.05)*i/n for i in range(n)]+[T0]; v=[B(M,a,b) for a,b in zip(g[:-1],g[1:])]; z=B(M,0,.05); i=min(range(n),key=lambda i:v[i][0])
    say(min(x[0] for x in v)>0 and z[0]>0,'M=%d, J>=%dt: %d intervals on [.05t,%.1ft]: min B_* >= %.4f (near T = %.2ft), min a_* >= %.4ft; on (0,.05t]: B_* >= %.4f (T_b = %.2ft), a_* >= %.4ft'%(M,J[M],n,T0,v[i][0],g[i],min(x[2] for x in v),z[0],z[1],z[2]))
    print('     T/t: a_*/t >=  '+'  '.join('%g: %.3f'%(T,B(M,T,T)[2]) for T in (.1,.25,.5,1.,1.5,2.,2.5,3.,4.,5.) if T<=T0))
    last=max(T/20 for T in range(20,200) if lo(e_low(M,T/20))>0 and all(B(M,s/20,s/20)[0]>0 for s in range(20,T+1,1)))
    print('     at single points the criterion holds up to T = %.2ft; at T = 50t the bound e(T) is %.1f < 0: nothing follows'%(last,mpf(e_low(M,50).b)))
    say(B(M,T0*1.25,T0*1.25)[0]<0,'control, must fail: T = %.3ft: B_* = %.3f'%(T0*1.25,B(M,T0*1.25,T0*1.25)[0]))
w3=iv.mpf('.95'); say(B(8,1.,1.)[0]<0,'control, must fail: d = 2 (sum .95 for L = 512 in the place of w_3), M = 8, T = t: %.2f'%B(8,1.,1.)[0]); w3=iv.mpf('0.2527311')
for M,T0 in ((6,.6),(8,2.4)):     # J = 0 is enough at low temperature (e(T) increases with J): the pairing is also in the hop
    J[M]=0; n=int((T0-.05)*100+.5); g=[.05+(T0-.05)*i/n for i in range(n)]+[T0]; m=min([B(M,0,.05)[0]]+[B(M,a,b)[0] for a,b in zip(g[:-1],g[1:])]); say(m>0,'M=%d, every J>=0: B_* >= %.3f for all T in (0,%.1ft]'%(M,m,T0))
J[5]=40; KAP[5]=Q(70813,10000); b=max(B(5,T/10,T/10)[0] for T in range(1,26)); say(b<0,'control, must fail: M = 5, best of T = .1t, .2t, .., 2.5t: %.3f'%b)
print('RESULT: '+('all passed' if not bad else 'FAILED'),' peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

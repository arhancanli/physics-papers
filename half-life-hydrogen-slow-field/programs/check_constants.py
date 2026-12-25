# Explicit numbers of the paper, in floating point (no part of the proofs). Exit code 0 only if all comparisons hold.
# --control replaces m_0 = 0.48 by 0.38 < kappa; the last step of Section 10 must then fail.
import sys, numpy as np
control='--control' in sys.argv; bad=0
def ok(name,cond,*v):
    global bad
    print(('ok   ' if cond else 'FAIL ')+name,*['%.5g'%x for x in v]); bad+=not cond
kap=0.4; m0=0.38 if control else 0.48; p=0.5; c0=1e-3; c2=.25+5*c0; Vs=1/(kap-.25)
ok('Sec 2.3: c_2 < kappa and c_2 < 0.3',c2<kap and c2<.3,c2)
ok('Lemma 6.1: (1-kappa+3c0)/(kappa-1/4-5c0) <= V_*',(1-kap+3*c0)/(kap-.25-5*c0)<=Vs,(1-kap+3*c0)/(kap-.25-5*c0),Vs)
ok('Lemma 8.4: 1-2c0-c2 > 0.69',1-2*c0-c2>.69,1-2*c0-c2)
a=kap*(1/m0-1); cs=np.sqrt(a*(1-kap)); ok('Lemma 10.1: Cauchy-Schwarz bound < 1-kappa',cs<1-kap,a,cs,1-kap)
for k,m in ((.26,.27),(.3,.31),(.45,.46)): ok('   the same for kappa=%.2f, m_0=%.2f'%(k,m),np.sqrt(k*(1/m-1)*(1-k))<1-k,np.sqrt(k*(1/m-1)*(1-k)),1-k)
# Lemma 7.1: the two brackets of the path
lo=[9,9,9]
for s in np.geomspace(1e-4,.1,30):
    f=np.linspace(1e-3,1,4001); f1=f*np.sin(s)+np.cos(s)-np.cos(f-s); lo[0]=min(lo[0],(f1/f**2).min())
    f=np.linspace(1,80,400001); f1=f*np.sin(s)+np.cos(s)-np.cos(f-s); lo[1]=min(lo[1],(f1/(f*s)).min())
    f=np.linspace(1e-3,np.pi,20001); f2=np.cos(s)-np.cos(s+f)-f*np.sin(s); lo[2]=min(lo[2],(f2/f**2).min())
ok('Lemma 7.1: f1 >= phi^2/4 on [0,1]',lo[0]>=.25,lo[0]); ok('Lemma 7.1: f1 >= s1 phi/3 for phi >= 1 (a <= 2 s1)',lo[1]>=1/3,lo[1]); ok('Lemma 7.1: f2 >= phi^2/40 on [0,pi]',lo[2]>=1/40,lo[2])
q=np.exp(-2); ok('Lemma 7.1: sum of the series <= exp(0.14 J), 0.14 c <= 7e-5, below 1/512',q<.14 and .14/(96*np.pi*np.e**2)<7e-5<1/512/4,q,.14/(96*np.pi*np.e**2),1/512)
# Section 8, exponents for small vartheta (delta_1 = vt/400, rho = 6 vt^1.5, beta = 8 vt^4)
for vt in (1e-8,1e-10,1e-12):
    d1=vt/400; rho=6*vt**1.5; be=8*vt**4; r2=d1*vt**.5/4; K1=1e4; c7=vt**1.5/K1; u=d1*vt**.5
    t='vt=%.0e: '%vt
    ok(t+'integral of k_0 <= rho/2',(vt+6*d1)**1.5/(3*(1-be))+2*c7*(K1+2)<=rho/2)
    ok(t+'loss of W at 1/2-3 delta_1 is 4.9 delta_1^1.5 = 0.245 delta_1 vt^0.5',abs((6*d1)**1.5/3/(.245*u)-1)<1e-3,(6*d1)**1.5/3/u)
    ok(t+'(1) edges in time',2*(rho/2+4.9*d1**1.5-rho-10*d1**1.5)<=-rho)
    ok(t+'(2) left cut <= 2*0.35 and the balance in (8.9)',.1*np.sqrt(1+6/400)<=.101 and .101+.245<=.35 and 2*.9-.7>2/4)
    ok(t+'(3) right cut',abs(2*(1/3+rho/2)-(2/3+4*rho)+3*rho)<1e-15)
    ok(t+'sqrt(beta) <= rho_2/2',np.sqrt(be)<=r2/2,np.sqrt(be)/r2)
    ok(t+'0.6 vt > 28 rho',.6*vt>28*rho,28*rho/(.6*vt))
k=np.geomspace(1e-6,1,400); ok('Step 1: 2k^2/c7^3-1/k >= 1 for c7 <= k <= 1',(2*k*k/1e-18-1/k>=1).all())
ok('Section 12: 61 exp(-10) < 0.0028, sqrt < 0.053',61*np.exp(-10)<.0028 and np.sqrt(61*np.exp(-10))<.053,61*np.exp(-10))
ok('Section 9: rectangle inside the range of Lemma 6.1',(1-kap)/4<=1/4); ok('Section 9: 2/3+2 delta < 0.9 for delta <= 1/10',2/3+.2<.9)
print('RESULT check_constants','FAILED' if bad else 'PASSED'); sys.exit(int(bad>0))

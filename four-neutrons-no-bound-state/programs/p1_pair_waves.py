# Program 1, pair inequality, part 3: all other partial waves, pointwise: eps (L+1/2)^2/r^2 + V >= 0 on (0,infinity) (Hardy: k^2 >= (L+1/2)^2/r^2), eps=0.05
# S=0: L=4,6,..; S=1,J=L: 1,3,5,..; S=1,J=L+-1: J=8,10,... . polynomials in the shift j=J-J0>=0 (or in Lambda=L(L+1)) with coefficients >0 on every ball in r
import sys, os, time, resource; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from p1_pair_count import *
EPS=arb('0.05')
def small_radials(S,ball,y): # valid for balls inside (0,.35]: (1-e^{-t})/t in [1-t/2,1], t=2.1 r^2<=y
    f=1-arb(float(y)/4,float(y)/4); u=lambda mu:(CC*CC*((mu*ball)**2+3*mu*ball+3)*(-mu*ball).exp()*ball/mu**3); x=MU*ball; W=1/(1+((ball-R0)/AA).exp()); o={}
    for (s,t),(I,p0,q,R) in PAR.items():
        if s==S: o[t]=(I*(u(MU)*f*f)**2+(p0+x*(q+x*R))*W)/HMb
    o['y']=OPE*(CC*ball/MU0*(-MU0*ball).exp()*f)/HMb; o['tp']=OPE*u(MU0)*f*f/HMb
    if MAG: ms,mt=mag0(ball); o['y']=o['y']+ms; o['tp']=o['tp']+mt
    return o
def rad(S,a,b):
    ball=arb((a+b)/2,(b-a)/2*(1+1e-9))
    if b<=.05: return small_radials(S,ball,2.1*b*b*1.0001),ball
    m=arb((a+b)/2); h=arb(0,(b-a)/2*(1+1e-9)); ctx.cap=2; c=radials(S,m); d=radials(S,arb_series([m+h,1])); return {k:c[k]+d[k][1]*h for k in c},ball
def pmul(p,q): o=[arb(0)]*(len(p)+len(q)-1); [o.__setitem__(i+j,o[i+j]+x*y) for i,x in enumerate(p) for j,y in enumerate(q)]; return o
def padd(p,q): n=max(len(p),len(q)); return [(p[i] if i<len(p) else arb(0))+(q[i] if i<len(q) else arb(0)) for i in range(n)]
def check(a,b):
    out={}; o,r=rad(0,a,b); r2=r*r
    A=-3*o['y']+o['c']; B=o['l2']; La=arb(20); out['S0 L>=4']=[EPS*(La+0.25)+r2*(A+La*B),EPS+r2*B]
    o,r=rad(1,a,b); A=o['y']+o['c']; T=o['tp']+o['t']; X=A+2*T-o['ls']+o['ls2']
    out['S1 J=L=1']=[EPS*2.25+r2*(X+2*o['l2'])]; La=arb(12); out['S1 J=L>=3']=[EPS*(La+0.25)+r2*(X+La*o['l2']),EPS+r2*o['l2']]
    # J=8+j: entries times r^2, as polynomials in j ; s12 entries are rational: multiply entry rows by (2J+1)=17+2j
    J=[arb(8),arb(1)]; c1=lambda x:[arb(x)]; w=[arb(17),arb(2)]; Jm=padd(J,c1(-1)); Jp=padd(J,c1(1)); Jq=padd(J,c1(2)); s=lambda p,z:[x*z for x in p]
    da=padd(padd(s(pmul(padd(J,c1(-.5)),padd(J,c1(-.5))),EPS),s(c1(1),r2*A)),padd(padd(s(pmul(Jm,J),r2*o['l2']),s(Jm,r2*o['ls'])),s(pmul(Jm,Jm),r2*o['ls2'])))
    db=padd(padd(s(pmul(padd(J,c1(1.5)),padd(J,c1(1.5))),EPS),s(c1(1),r2*A)),padd(padd(s(pmul(Jp,Jq),r2*o['l2']),s(Jq,-r2*o['ls'])),s(pmul(Jq,Jq),r2*o['ls2'])))
    da=padd(pmul(da,w),s(Jm,-2*r2*T)); db=padd(pmul(db,w),s(Jq,-2*r2*T)); off2=s(pmul(J,Jp),36*r2*r2*T*T); det=padd(pmul(da,db),s(off2,arb(-1)))
    out['S1 J=L+-1>=8']=da+det; return out
def small(a,b):
    bad=[k for k,v in check(a,b).items() if not all(bool(x>0) for x in v)]; return bad
if __name__=="__main__":
    t0=time.time(); st=[(0.,.01)]; e=.01
    while e<40: n=e*1.02; st.append((e,n)); e=n
    st=st[::-1]; cnt=0; fail=[]; mn=1
    while st:
        a,b=st.pop(); cnt+=1; bad=small(a,b)
        if bad:
            if b-a<1e-5: fail.append((a,b,bad)); 
            else: m=(a+b)/2; st+= [(m,b),(a,m)]
        if len(fail)>3 or cnt>200000: break
    # beyond R=e: r^2|V| <= decreasing majorant: check eps*(1/4)*... >= r^2 * 60 J^2 * sum|radials| at R
    o0,_=rad(0,e,e*1.0000001); o1,_=rad(1,e,e*1.0000001); tail=max(float(abs(v).upper()) for v in list(o0.values())+list(o1.values()))*e*e*100
    print('cells',cnt,'fail',fail,'R=%.1f'%e,'tail size (r^2 * 100 * largest radial function) %.1e < .05'%tail,'t %.0f'%(time.time()-t0)); print('magnetic term',MAG); print('PAIR PART 3','PASSED' if not fail and not st and tail<.02 else 'FAILED','rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)

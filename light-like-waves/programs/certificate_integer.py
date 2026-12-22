"""Lemma 4.1 (certificate), program (b): integer and rational arithmetic only, no floating point in the proof.

Same statement as in certificate_ball.py:  w(n) = <n| exp((k/2)(T+T*) - v m^2) |0>,  q(n) = exp(-s n^2/2) w(0)/w(n),
and  sum_n q(n) e^{inx} > 0  for all real x.   Lemma 4.1 is the case k = 16, v = 3/20, s = 2/5.

Method: Taylor series of the exponential (all terms non-negative after a shift) in fixed point with directed rounding;
the series is a polynomial in y = cos x plus a bounded error; it is positive if all its Bernstein coefficients on [-1,1]
are positive (with exact subdivision if necessary).
Three controls with wrong data must be refused.   Exit status 0 only if everything is as expected."""
import sys
from fractions import Fraction as Fr
from math import comb,factorial
def expbounds(x,terms=400):          # rational bounds for e^x, x Fraction, any sign
    if x<0: a,b=expbounds(-x,terms); return 1/b,1/a
    s=t=Fr(1); 
    for i in range(1,terms):
        t=t*x/i; t=Fr(int(t*2**300)+1,2**300); s+=t
        if i>2*x+5 and t<Fr(1,2**250): break
    return s-Fr(3*terms,2**250),s+Fr(3*terms,2**250)
def cert(k,v,s,N=36,n1=24,bits=400,depth=26):
    S=1<<bits; c=v*N*N; M=2*N+1; diag=[c-v*(i-N)**2 for i in range(M)]; h=k/2
    lo=[0]*M; hi=[0]*M; lo[N]=hi[N]=S; sl=lo[:]; sh=hi[:]; j=0
    while True:
        j+=1; nl=[];nh=[]
        for i in range(M):
            a=diag[i]*lo[i]+h*((lo[i-1] if i else 0)+(lo[i+1] if i<M-1 else 0)); b=diag[i]*hi[i]+h*((hi[i-1] if i else 0)+(hi[i+1] if i<M-1 else 0))
            a/=j;b/=j; nl.append(a.numerator//a.denominator); nh.append(-((-b.numerator)//b.denominator))
        lo,hi=nl,nh; sl=[x+y for x,y in zip(sl,lo)]; sh=[x+y for x,y in zip(sh,hi)]
        if j>4*(c+k)+20 and max(hi)<=2: break
    ec=expbounds(c)[1]
    def leak(n):
        J=2*(N+1)-n; return 2*h**J/factorial(J)*expbounds(k*k/4/(J+1))[1]*ec
    w=[(Fr(sl[N+n],S),Fr(sh[N+n]+4*M,S)+leak(n)) for n in range(n1)]
    q=[]
    for n in range(n1):
        e=expbounds(-s*n*n/2); q.append((e[0]*w[0][0]/w[n][1],e[1]*w[0][1]/w[n][0]))
    def t(n): return w[0][1]/expbounds(c)[0]*factorial(n)*(1/h)**n*expbounds(-(s/2-v/3)*n*n+v*n/6)[1]
    if s/2-v/3<=0 or not (2*t(n1+1)<t(n1) and t(n1+2)*t(n1)<t(n1+1)**2*2): return False,None
    R=lambda x:Fr(int(x*2**160),2**160)
    mid=[R((a+b)/2) for a,b in q]; err=sum(2*((b-a)/2+Fr(1,2**158)) for a,b in q)+4*t(n1)
    # polynomial in y
    T0=[Fr(1)];T1=[Fr(0),Fr(1)];P=[Fr(0)]*n1; P[0]+=mid[0]-err; P[1]+=2*mid[1]
    for n in range(2,n1):
        T2=[Fr(0)]+[2*x for x in T1]
        for i,x in enumerate(T0): T2[i]-=x
        T0,T1=T1,T2
        for i,x in enumerate(T1): P[i]+=2*mid[n]*x
    d=n1-1; # y=-1+2u
    Pu=[Fr(0)]*(d+1)
    for i,x in enumerate(P):
        for a in range(i+1): Pu[a]+=x*comb(i,a)*(-1)**(i-a)*2**a
    B=[sum(Pu[i]*Fr(comb(j_,i),comb(d,i)) for i in range(j_+1)) for j_ in range(d+1)]
    stack=[(B,0)]; cnt=0; mn=None
    while stack:
        b,dp=stack.pop(); cnt+=1
        if b[0]<=0 or b[-1]<=0: return False,None
        m=min(b)
        if m>0: mn=m if mn is None else min(mn,m); continue
        if dp>=depth: return False,None
        L=[];Rr=[];cur=b[:]
        while cur: L.append(cur[0]);Rr.append(cur[-1]);cur=[(x+y)/2 for x,y in zip(cur,cur[1:])]
        stack+= [(L,dp+1),(Rr[::-1],dp+1)]
    return True,(float(mn),cnt)
if __name__=='__main__':
    F=Fr; ok,r=cert(F(16),F(15,100),F(4,10))
    print('k=16 v=3/20 s=2/5:',('smallest Bernstein coefficient %.4e, pieces %d -> positive'%r) if ok else 'NOT PROVED',flush=True)
    for name,p in (('s=1/16',(F(16),F(15,100),F(1,16))),('v=3/5',(F(16),F(6,10),F(4,10))),('k=8',(F(8),F(15,100),F(4,10)))):
        bad=cert(*p)[0]; ok=ok and not bad; print('control',name,'->','ACCEPTED (an error)' if bad else 'refused',flush=True)
    print('RESULT certificate_integer:','VERIFIED' if ok else 'FAILED'); sys.exit(0 if ok else 1)

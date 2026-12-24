# Program B for the scalar conditions (S), (F) of the window argument and for the pair inequality (3.5) of the paper, called (G) here (ball arithmetic, python-flint).
# Written separately from scalarA.py: R(q) comes from its integral representation (no polylogarithm), sup_d(-F) from its critical curve d=r^3.   usage: python scalarB.py TABLE
import sys
from flint import arb, ctx, fmpq, fmpq_poly
ctx.prec=100
L=[l.split() for l in open(sys.argv[1]) if l.strip()]; Nm=[[fmpq(int(round(float(x)*10**6)),10**6) for x in r] for r in L[6:11]]
co=[sum((Nm[a][a] for a in range(5)),fmpq(0))]+[2*sum((Nm[a][a+l] for a in range(5-l)),fmpq(0)) for l in range(1,5)]
ok=True; pi=arb.pi(); lo=lambda z: arb(z.lower())
# (S): with k=pi-q: sum_l co_l cos(l k) <= R(q)/(4(1-cos q)); R(q)=int_0^q (q-t) f(t) dt, f(t)=2 ln(2cos(t/2)) concave and decreasing on (0,pi).
# I(q)=int_0^q f is concave too, so the trapezoidal rule gives lower bounds of I and then of R.
f=lambda t: 2*(2*(t/2).cos()).log()
nh=lambda q: sum(((-1)**l*arb(co[l])*(l*q).cos() for l in range(5)),arb(0))
q0=arb(1)/50; z=nh(arb(q0/2,float(q0)/2*1.001)); s0=bool(z<f(q0)/4); ok&=s0       # q<=q0: R>=q^2 f(q0)/2 and 1-cos q<=q^2/2
t=arb(0); I=arb(0); R=arb(0); ft=f(t); m=9.; n=0
grid=[fmpq(k,20000) for k in range(1,401)]
while grid[-1]<fmpq(314,100): g=grid[-1]; grid.append(g+min(fmpq(int(float(g)*10**7*3),10**11),fmpq(1,1500)))
grid=[g for g in grid if g<fmpq(31415,10000)]
for k,g in enumerate(grid):
    b=arb(g); fb=f(b); h=b-t; I2=lo(I+h*(ft+fb)/2); R2=lo(R+h*(I+I2)/2)
    e=arb(grid[k+1]) if k+1<len(grid) else pi                                       # R increases on (0,pi)
    if g>=fmpq(1,50):
        d=R2/(4*(1-e.cos()))-nh(arb((b+e)/2,float((e-b).upper())/2*1.001)); ok&=bool(d>0); m=min(m,float(d.lower())); n+=1
    t,I,R,ft=b,I2,R2,fb
print('(S) small q:',s0,' smallest difference %.6f on %d cells'%(m,n),'OK' if ok else 'FAIL')
# (F1): -F(d,s)<=C s^2 for all d>=0, s<=smax. For fixed s the maximum of -F=2-d-1/r-s/2 is at d=0 or at a critical point d=r^3, s=r^2-r^6, 0<r<=1.
# There r(C s^2+F) = (1-r)^2 Q(r) with a polynomial Q; Q>0 is checked by bisection.
x=fmpq_poly([0,1])
def curve(C,smax):
    s=x**2-x**6; p=C*x*s*s+1-2*x+x**4+x*s/2; w=(1-x)**2; Q=p//w; assert Q*w==p
    st=[(fmpq(0),fmpq(1))]; c=0; cs=Q.coeffs()
    while st:
        a,b=st.pop(); c+=1
        if c>20000: return False
        r=arb((a+b)/2,float(b-a)/2*1.001); q=arb(cs[-1]); u=r*r
        if u-u*u*u>arb(smax): continue
        for y in reversed(cs[:-1]): q=q*r+arb(y)
        if q>0: continue
        st+=[(a,(a+b)/2),((a+b)/2,b)]
    st=[(fmpq(0),smax)]                     # d=0: 2-1/sqrt(s)-s/2<=C s^2
    while st:
        a,b=st.pop(); c+=1
        if c>40000: return False
        if 2-1/arb(b).sqrt()-arb(a)/2-arb(C*a*a)<0: continue
        st+=[(a,(a+b)/2),((a+b)/2,b)]
    return True
for C,sm in ((fmpq(3,10),fmpq(29,100)),(fmpq(9,10),fmpq(33,100)),(fmpq(141,100),fmpq(1))):
    r=curve(C,sm); ok&=r; print('-F<=%s s^2 for s<=%s: %s'%(C,sm,r))
# (F2): Pi(1.002 a)<=0.95*0.009*h(a), Pi(a)=sum_{j>=6}(2/j) gbar(2a/j^2); steps a -> a+a/700 with upper sums; tail sum_{j>J} j^-5 <= 1/(4 J^4)
def gb(z):
    z=arb(z.upper()); q=z*z
    if z<arb('0.29'): return arb('0.3')*q
    if z<arb('0.33'): return arb('0.9')*q
    v=arb('1.41')*q; return v if v<0.5 else arb(1)/2
def Pi(a):
    J=6; v=arb(0)
    while J<40 or not 2*a/(J*J)<arb('0.29'): v+=arb(2)/J*gb(2*a/(J*J)); J+=1
    return v+arb('2.4')*a*a/(4*arb(J-1)**4)
hh=lambda a: a*a if a<2 else 4*a-4
c0=Pi(arb(2)*arb('1.002'))/4; ok&=bool(c0<arb('0.95')*arb('0.009')); a=arb(2); w=9.
while a<410:
    b=lo(a+a/700); d=1-Pi(b*arb('1.0021'))/(arb('0.95')*arb('0.009')*hh(a)); ok&=bool(d>0); w=min(w,float(d.lower())); a=b
print('(F) a<=2: %.5f ; 2<=a<=410: smallest relative room %.4f'%(float(c0.upper()),w))
# inequality (G): F(1+b,s)>=ax(b)/10-min(0.93 s,100 s^2), ax=min(b^2,|b|) (proved by hand in the paper); here once more on boxes 0<=d<=3, 0<=s<=3 outside |b|<1/20, s<1/20
def ineq():
    st=[(0.,3.,0.,3.)]; c=0; e=.05                       # dyadic multiples of 3/2^k: exact floats
    while st:
        d1,d2,s1,s2=st.pop(); c+=1
        if c>400000: return False,c
        if d1>=1-e and d2<=1+e and s2<=e: continue
        r=(arb(d2)**2+arb(s2)).sqrt(); lowF=1/r-2+arb(d1)+arb(s1)/2; b=arb(max(abs(d1-1),abs(d2-1))); ax=(b*b if b<1 else b)/10; m1=arb('0.93')*arb(s1); m2=100*arb(s1)*arb(s1)
        if lowF-ax+(m1 if m1<m2 else m2)>0: continue
        if d2-d1>=s2-s1: st+=[(d1,(d1+d2)/2,s1,s2),((d1+d2)/2,d2,s1,s2)]
        else: st+=[(d1,d2,s1,(s1+s2)/2),(d1,d2,(s1+s2)/2,s2)]
    return True,c
r=ineq(); ok&=r[0]; print('inequality (G) on boxes:',r)
print('RESULT scalarB','PASS' if ok else 'FAIL')

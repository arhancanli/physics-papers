# interval checks (python-flint/arb) of the two scalar conditions of the window certificate:
# (S) nhat(k) <= R(k)/(4(1+cos k)) ; (F) sum_{j>=6} (2/j) gbar(2a/j^2) <= cF' h(a), cF'=cF+4.5 t0=.009, with G(s)=sup_d(-F(d,s)) <= gbar(s)
# usage: python scalarA.py TABLE
import sys
from flint import arb, acb, ctx, fmpq
ctx.prec=80
L=[l.split() for l in open(sys.argv[1]) if l.strip()]; N=[[fmpq(int(round(float(x)*10**6)),10**6) for x in r] for r in L[6:11]]
c0=arb(sum((N[a][a] for a in range(5)),fmpq(0))); cl=[None]+[arb(2*sum((N[a][a+l] for a in range(5-l)),fmpq(0))) for l in range(1,5)]
pi=arb.pi(); z3=arb(3).zeta()
def nh(q):   # k=pi-q
    v=c0
    for l in range(1,5): v+=(-1)**l*cl[l]*(l*q).cos()
    return v
def R(q): return 2*(z3*3/4+acb(0,q).exp().__neg__().polylog(3).real)
ok=True
# 0<=q<=q0: R''=2 ln(2cos(q/2)) decreasing => R/(4(1-cos q)) >= R/(2q^2) >= ln(2cos(q0/2))/2
q0=arb(2)/100; lo=(2*(q0/2).cos()).log()/2; hi=nh(arb(q0/2,float(q0/2)*1.0001)); ok&=bool(hi<lo); print('small q: nhat<=',hi.upper(),' bound',lo.lower())
mn=9; a=q0; n=0
while a<pi:   # R increasing on [0,pi]; cells of relative width 2e-4
    b=a*arb('1.0002'); b=b if b<pi else pi; a0,b0=a.lower(),b.upper()
    left=R(a0)/(4*(1-b0.cos())); d=left-nh(a0.union(b0)); ok&=bool(d>0); mn=min(mn,float(d.lower())); n+=1
    if not (b<pi): break
    a=b.mid()
print('(S) min slack',mn,'cells',n,'OK' if ok else 'FAIL')
# (F1) F(d,s)+C s^2>0 for s<=smax. Analytic part: with r=sqrt(d^2+s), m=(r+d)/2: true if m^2>=3/(16C) (see the proof of Lemma 3.1 in the paper). Rest: boxes in (d,s).
def tier(C,smax):
    thr=float((arb(3)/(16*arb(str(C)))).sqrt().upper()); st=[(0.,min(1.,thr),0.,smax)]; n=0
    while st:
        d1,d2,s1,s2=st.pop(); n+=1
        if n>400000: return False,n
        rl=(arb(d1)**2+arb(s1)).sqrt(); ru=(arb(d2)**2+arb(s2)).sqrt()
        if ((rl+arb(d1))/2>thr): continue
        # -F = 2-d-1/r-s/2 is <= 2-d1-1/ru-s1/2 on the box; finer: monotone split
        v=2-arb(d1)-1/ru-arb(s1)/2-arb(str(C))*arb(s1)**2
        if v<0: continue
        if (d2-d1)>=(s2-s1): st+= [(d1,(d1+d2)/2,s1,s2),((d1+d2)/2,d2,s1,s2)]
        else: st+=[(d1,d2,s1,(s1+s2)/2),(d1,d2,(s1+s2)/2,s2)]
    return True,n
T=[(0.3,0.29),(0.9,0.33),(1.41,1.0)]
for C,sm in T:
    r=tier(C,sm); ok&=r[0]; print('G(s)<=%.2f s^2 for s<=%.2f'%(C,sm),r)
def gbar(x): # x upper bound (float) -> arb, nondecreasing
    if x<=.29: return arb('0.3')*arb(x)**2
    if x<=.33: return arb('0.9')*arb(x)**2
    return min(float((arb('1.41')*arb(x)**2).upper()),.5)*arb(1)
s5=arb(5).zeta()
def Pib(a):
    v=arb(0); t=s5
    for j in range(1,6): t-=arb(1)/j**5
    j=6
    while 2*a/j**2>.29: v+=arb(2)/j*gbar(2*a/j**2*(1+1e-12)); t-=arb(1)/j**5; j+=1
    return v+arb(2)*arb('0.3')*4*arb(a)**2*t
h=lambda a: a*a if a<2 else 4*a-4
# with a margin: Pi(1.002 a) <= 0.95*cF' h(a)
M=arb('0.95')*arb('0.009'); ok&=bool(Pib(2.0041)/4<M); print('a<=2: coefficient',Pib(2.0041)/4)
a=2.; mr=9; n=0
while a<400:
    b=a*1.002; d=M*h(a)-Pib(b*1.0021); ok&=bool(d>0); mr=min(mr,float((d/(M*h(a))).lower())); a=b; n+=1
print('(F) 2<=a<=400: min relative slack',mr,'steps',n)
print('RESULT scalarA','PASS' if ok else 'FAIL')

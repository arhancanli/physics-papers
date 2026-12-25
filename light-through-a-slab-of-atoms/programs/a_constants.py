# Interval arithmetic (mpmath.iv): the constants of Lemma 4.3 for ALL 0 < r0 <= 0.1, 0 <= q < k <= 0.1, and the static norm of Lemma 7.1.
# F = gh^2, gh(x) = 48 J3(x)/x^3 = 48 B3, gh' = -48 x B4, gh'' = -48 B4 + 48 x^2 B5, B_n(x) = J_n(x)/x^n.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, mem
guard()
from mpmath import iv
iv.prec=130; I=iv.mpf
up=lambda x: I(x.b); lo=lambda x: I(x.a); hull=lambda a,b: I([a.a,b.b])
fact=[1]
for j in range(1,140): fact.append(fact[-1]*j)
def B(n,x):   # power series at a point, remainder by the alternating/geometric tail
    y=x*x/4; t=I(1)/(2**n*fact[n]); s=t; j=0
    while True:
        j+=1; t=-t*y/(j*(j+n)); s+=t
        if j>2*float(x.b)+20 and abs(t).b<1e-28: break
    return s+I([-1,1])*abs(t)*2
h=I(1)/64; N=64*32; XE=I(32)       # cells [i h,(i+1)h], up to x=32
Bmax=[I(1)/(2**n*fact[n]) for n in range(7)]
def cellB(n,i,mid):   # |B_n'| = x|B_{n+1}| <= min(x Bmax_{n+1}, x^{-n}) (|J|<=1)
    xr=h*(i+1); l=xr*Bmax[n+1]
    if i>0:
        l2=(h*i)**(-n); l=l2 if l2.b<l.b else l
    return B(n,mid)+I([-1,1])*up(l)*h/2
# corrections from coth(rho/2)=1+eps, eps=2/(e^rho-1), all decreasing for rho>=6.18
P=2*iv.pi; k=I('0.1'); lam=1-k/P; rm=P-k; nu0=iv.sqrt(1-(k/rm)**2); sm=rm*nu0; E=iv.exp(sm)
eps=up(2/(E-1)); e1=up(sm*2*E/(E-1)**2); e2=up(sm*sm*2*E*(E+1)/(E-1)**3)     # eps, rho|eps'|, rho^2 eps''
Fc=[];mc=[]
for i in range(N):
    x=hull(h*i,h*(i+1)); mid=h*i+h/2; b3,b4,b5=[cellB(n,i,mid) for n in (3,4,5)]
    g=48*b3; g1=-48*x*b4; g2=-48*b4+48*x*x*b5; F=g*g; F1=2*g*g1; F2=2*(g1*g1+g*g2)
    F=I([max(0,F.a),F.b]); corr=2*abs(x*F1)*e1+F*(2*e1+e2)
    A=x*x*F2-2*x*F1+2*F; Bb=F-x*F1             # rho^3 H'' and -rho^2 H' without the eps terms
    aA=up(abs(A))*(1+eps)+up(corr); aB=up(abs(Bb))*(1+eps)+up(F)*e1
    same = A.a>=0 and Bb.a>=0
    # w_y^2 d_x^2 H = (sin^2 cos^2 A - sin^4 B)/rho : if A,B>=0 its modulus is <= max(A/4,B); the eps terms are added in full
    if same: m=max((up(abs(A))*(1+eps)/4),(up(abs(Bb))*(1+eps)),key=lambda z:z.b)+up(corr)/4+up(F)*e1
    else: m=aA/4+aB
    Fc.append(up(F)); mc.append(up(m))
# tail x>=32: |J_n(x)|^2 <= (2/pi)/sqrt(x^2-n^2) (n>1/2), so <= c/x with c=(2/pi)/sqrt(1-25/1024)
c=up((2/iv.pi)/iv.sqrt(1-I(25)/1024)); q48=I(48)**2
tF=lambda x:q48*c/x**7; tm=lambda x:(q48*c/x**5)*(4+2+1/x+1+2/x**2)*(1+eps+e1+e2)   # |x^2F''|<=2 q48 c(2)/x^5, |xF'|<=2 q48 c/x^6
def majorant(cells,tail):
    M=[None]*N; cur=up(tail(XE))
    for i in range(N-1,-1,-1):
        if cells[i].b>cur.b: cur=cells[i]
        M[i]=cur
    return M
def consts(M,ti,tl):   # int_0^inf Mbar, and sup over delta<=delta1 of delta*(Mbar(delta)+int_delta^inf Mbar/x)
    S=sum(M,I(0))*h+ti; J=[None]*(N+1); J[N]=tl
    for i in range(N-1,0,-1): J[i]=J[i+1]+M[i]/i          # int over cell of 1/x <= 1/i
    d1=P*lam/10; best=h*(M[0]+M[0]*iv.exp(-1)+J[1])
    i=1
    while (h*i).a<=d1.b:
        v=h*(i+1)*(M[i]+J[i]); best=v if v.b>best.b else best; i+=1
    return up(S),up(best)
MF=majorant(Fc,tF); Mm=majorant(mc,tm)
IF,LF=consts(MF,q48*c/(6*XE**6),q48*c/(7*XE**7)); Im,Lm=consts(Mm,tm(XE)*XE/4,tm(XE)/5)
rL=lambda L: L/(P*lam)      # r0 * sum_n Mbar(2 pi lam n r0)/n
f1=(1+eps)/(nu0*lam); f2=(1+eps+e1)/(nu0**2*(1+nu0)*lam)
base=IF/lam+4*rL(LF); C1=up(f1*base); C2=up(f2*base); C3=up(Im/(2*lam*lam)+2/lam*rL(Lm))
print('int Fbar <= %.4f (true int F = 2.4082), int mbar <= %.4f'%(IF.b,Im.b))
print('CERTIFIED for r0 in (0,0.1], q<k<=0.1:  -(C2 k^2+C3 q^2) <= r0 (J(k,q,0)-J_0) <= C1 k^2+C3 q^2')
print('  C1 = %.4f  C2 = %.4f  C3 = %.4f'%(C1.b,C2.b,C3.b))
W=I(0)     # sum d^2 W_d, |d_k v_d| <= k W_d at q=0
for a in range(0,9):
    for b in range(0,9):
        if a==b==0: continue
        mu=(1 if a==0 else 2)*(1 if b==0 else 2); G2=P*P*(a*a+b*b); s=iv.sqrt(G2-k*k)
        for d in range(1,9): W+=d*d*mu*P*(2/s+max(P*P*b*b,k*k,key=lambda z:I(z).b)*(1+s*d)/s**3)*iv.exp(-s*d)
print('  d_k J at q=0:  0 <= d_k J(k,0,0) <= 2 C1 (1+3e-4) k/r0 ;  Q-part <= %.4f k Q^2'%(up(W).b+1e-6))
# static norm at lateral vector |q|<=0.1, r0<=0.1 : chains along the dipole direction, K_0(x) <= sqrt(pi/2x) e^-x
K=lambda x: iv.sqrt(iv.pi/(2*x))*iv.exp(-x); s=I(0)
for m in range(1,12):
    for n in range(1,12): s+=m*m*4*(P*n)**2*K(P*n*(m-I('0.2')))
print('  |Kst0(q)-Kst0(0)| <= %.5f q^2 -> %.5f ; static norm <= 4.516812+0.0306+%.5f+2*0.1654874 = %.5f (< 4.9)'%(up(s).b+1e-9,(up(s)*k*k).b,(up(s)*k*k).b,(I('4.516812')+I('0.0306')+s*k*k+2*I('0.1654874')).b))
ok = C1.b<=3.43 and C2.b<=1.76 and C3.b<=3.91 and up(W).b<=0.046 and up(s).b<=0.594 and (I('4.516812')+I('0.0306')+s*k*k+2*I('0.1654874')).b<4.9
print('RESULT %s, mem %.0f MB'%('ok' if ok else 'BAD',mem()))

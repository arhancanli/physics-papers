# PROGRAM B: exact rationals only. Shell sums over l are NOT used: closed shell density and shell kernel through u_n(r) = r R_n0(r):
#  sum_l (2l+1) R_nl(r)^2 = u_n'^2 + u_n^2 (2/r - 1/n^2) ;  Pi_n(x,y) = (1/4 pi) [u_n(X) u_n'(Y) - u_n'(X) u_n(Y)]/|x-y|,
#  X,Y = (|x|+|y| +- |x-y|)/2.  a_n = (4/3)(2 D_n - E_n), s = sum a_n, tail by interpolation of the analytic function F(1/n^2) = n^3 a_n.
import os,sys,json,time,resource
from fractions import Fraction as Q
from math import factorial as F,comb
N=int(sys.argv[1]);K=int(sys.argv[2]);bad=sys.argv[3] if len(sys.argv)>3 else ''
def u(n): # n^{3/2} u_n = e^{-r/n} sum_j c_j r^j
    c=[Q(0)]*(n+1)
    for i in range(n): c[i+1]=Q(2)*Q(comb(n-1,i),F(i+1))*Q(-2,n)**i
    return c
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b,s=1):
    m=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(m)]
def lap(p,c): return sum((x*F(i)/c**(i+1) for i,x in enumerate(p) if x),Q(0))
def der(p,n): return add([i*p[i] for i in range(1,len(p))],p,-Q(1,n))   # derivative of p e^{-r/n}, polynomial part
# phi_1s = 1/r - e^{-2r}(1/r+1);  phi_2p = 1/r - e^{-r}(1/r+3/4+r/4+r^2/24)
p1=[Q(1),Q(1)];p2=[Q(1),Q(3,4),Q(1,4),Q(1,24)]                        # times 1/r
def D(n):
    c=u(n);d=der(c,n);rho=mul(d,d);cc=mul(c,c)
    rho=add(rho,[2*x for x in cc[1:]]);rho=add(rho,cc,-Q(1,n*n))        # density polynomial, e^{-2r/n}
    t=Q(2,n); r1=[Q(0)]+mul(rho,p1); r2=[Q(0)]+mul(rho,p2)              # r^2 * (1/r) = r
    return lap(r2,t+1)-lap(r1,t+2)
def two(W,g,c): # int_{0<Y<X} e^{-c(X+Y)} sum W_ab X^a Y^b * g(X,Y)
    T={}
    for (a,b),x in W.items():
        for (i,j),y in g.items(): T[a+i,b+j]=T.get((a+i,b+j),0)+x*y
    A=max(a for a,b in T);B=max(b for a,b in T); f=[Q(F(m))/(2*c)**(m+1) for m in range(A+B+1)]
    s=Q(0);I=[Q(0)]*(A+1)
    for b in range(B+1):
        for a in range(A+1): I[a]=((b*I[a] if b else Q(F(a))/c**(a+1))-f[a+b])/c
        s+=sum((T[a,b]*I[a] for a in range(A+1) if (a,b) in T),Q(0))
    return s
# 1s: 8pi^2 (1/pi)(1/4pi) = 2, weight sigma^2/2 - D^2/6 ; 2p averaged over m: 8pi^2 (1/4pi)(1/24)(1/4pi) = 1/48,
# weight (1/D) int_{-D}^{D} r1 r2 (r1^2+r2^2-D^2)/2 dt, r1,r2 = (sigma +- t)/2
def pw(sg,m): return {(m-k,k):Q(comb(m,k)*sg**k) for k in range(m+1)}
def pm(a,b):
    r={}
    for k,x in a.items():
        for q,y in b.items(): z=(k[0]+q[0],k[1]+q[1]); r[z]=r.get(z,0)+x*y
    return r
def lc(*t):
    r={}
    for c,p in t:
        for k,x in p.items(): r[k]=r.get(k,0)+c*x
    return r
s2,s4,d2,d4=pw(1,2),pw(1,4),pw(-1,2),pw(-1,4)
g1=lc((Q(1),s2),(-Q(1,3),d2))                                            # 2*(s2/2-d2/6)
# r1 r2=(s^2-t^2)/4, (r1^2+r2^2-D^2)/2=(s^2+t^2)/4-D^2/2: product=(s^4-t^4)/16-(s^2-t^2)D^2/8; int dt/D = s4/8-d4/40-s2 d2/4+d4/12
g2=lc((Q(1,48)/8,s4),(Q(1,48)*(Q(1,12)-Q(1,40)),d4),(-Q(1,48)/4,pm(s2,d2)))
def E(n):
    c=u(n);d=der(c,n);W={}
    for a,x in enumerate(c):
        for b,y in enumerate(d):
            if x and y: W[a,b]=W.get((a,b),0)+x*y; W[b,a]=W.get((b,a),0)-x*y
    x=two(W,g1,1+Q(1,n)),two(W,g2,Q(1,2)+Q(1,n))
    return x[0]-x[1]*(Q(101,100) if bad=='exch' else 1)
def dec(q,k=28): s='-' if q<0 else ''; q=abs(q); return s+str(q.numerator//q.denominator)+'.'+str((q.numerator%q.denominator)*10**k//q.denominator).zfill(k)
t0=time.time();nF=[]
for n in range(1,N+1): nF.append(Q(4,3)*(2*D(n)-E(n)))                   # n^3 a_n = F(1/n^2)
if bad=='shell': nF[N-3]+=Q(1,10**6)
part=sum((x/n**3 for n,x in enumerate(nF,1)),Q(0))
# bound of |F| on |eps| = rho = 1/64 (Section 5 of the paper): e^{2g} <= e^20 e^{.65 r}
e20=Q(485165196);dl=Q(35,100)
q2=mul([Q(3,2),Q(9,8)],[Q(3,2),Q(9,8)]);den=add([4*x for x in q2],[Q(0),Q(8),Q(4,64)])
Bd=Q(8,3)*e20*lap(mul(den,[Q(0),Q(1),Q(3,4),Q(1,4),Q(1,24)]),dl)        # (4/3)*2*int
# |W|<= 2*4*sigma*(3/2+9/8 sigma) e^20 e^{.325 sigma}; int over Y<X = (1/2) int sigma dsigma
w=[Q(0),Q(0),Q(12),Q(9)]
Bx=Q(4,3)*e20/2*(lap(mul(w,[Q(0),Q(0),Q(1)]),1-Q(325,1000))+lap(mul(w,[Q(0)]*4+[Q(1,48*8)]),Q(1,2)-Q(325,1000)))
Bf=Bd+Bx
# interpolation in the last K shells (Newton), exact power coefficients
xs=[Q(1,n*n) for n in range(N-K+1,N+1)];dd=nF[N-K:]
for j in range(1,K):
    for i in range(K-1,j-1,-1): dd[i]=(dd[i]-dd[i-1])/(xs[i]-xs[i-j])
p=[Q(0)];base=[Q(1)]
for j in range(K): p=add(p,[dd[j]*z for z in base]);base=mul(base,[-xs[j],Q(1)])
rho=Q(1,64);prod=Q(1)
for x in xs: prod*=x/(rho-x)
err=Bf*prod*rho/(rho-Q(1,(N+1)**2))
def hz(s,M0,M=400): # sum_{n>=M0} n^-s, bracket by Euler-Maclaurin (completely monotone: consecutive sums enclose)
    a=sum((Q(1,n**s) for n in range(M0,M)),Q(0))+Q(1,(s-1)*M**(s-1))+Q(1,2*M**s)
    B=[Q(1,6),Q(-1,30),Q(1,42),Q(-1,30),Q(5,66)];r=[]
    for k,b in enumerate(B,1):
        z=b/F(2*k)
        for i in range(2*k-1): z*=s+i
        a+=z/Q(M)**(s+2*k-1); r.append(a)
    return min(r[-1],r[-2]),max(r[-1],r[-2])
lo=hi=part
for k,c in enumerate(p):
    a,b=hz(3+2*k,N+1); lo+=c*(a if c>0 else b); hi+=c*(b if c>0 else a)
z=hz(3,N+1)[1]; lo-=err*z;hi+=err*z
print("B: N=%d K=%d |F|<=%.3e interpolation error %.2e, F(0)~%s"%(N,K,float(Bf),float(err),dec(p[0],14)))
print("B: s in [%s, %s] width %.2e"%(dec(lo),dec(hi),float(hi-lo)),"time %.0f s peak MB %.0f"%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
if not bad: json.dump([str(x) for x in nF],open(os.path.join(os.environ['OUT'],'b_shells.json'),'w'))

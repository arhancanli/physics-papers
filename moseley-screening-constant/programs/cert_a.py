# PROGRAM A: sums over l with Slater integrals and 3j weights, exact fmpq; tail with ball arithmetic (Lagrange form), other radius constant
import os,sys,json,time,resource
from flint import fmpq,fmpq_poly,fmpz,arb,arb_mat,ctx
from math import factorial as F
N=int(sys.argv[1]);K=int(sys.argv[2]);bad=sys.argv[3] if len(sys.argv)>3 else ''
ctx.prec=600
fac=[fmpz(1)]
for i in range(1,8*N+60): fac.append(fac[-1]*i)
x=fmpq_poly([0,1])
def mom(p,a,sh=0): # int r^sh p(r) e^{-a r} dr
    s=fmpq(0)
    for i in range(p.degree()+1):
        if p[i]!=0: s+=p[i]*fac[i+sh]/a**(i+sh+1)
    return s
def prim(q,a):     # S with int_0^r q e^{-as} ds = S(0) - e^{-ar} S(r)
    n=q.degree();S=[fmpq(0)]*(n+2)
    for j in range(n,-1,-1): S[j]=(q[j]+(j+1)*S[j+1])/a
    return fmpq_poly(S)
def rad(n,l):      # R_nl = sqrt(N2) e^{-r/n} p, returns p, N2
    c=[fmpq(0)]*n
    for i in range(n-l): c[l+i]=fmpq((-1)**i*fac[n+l],fac[n-l-1-i]*fac[2*l+1+i]*fac[i])*fmpq(2,n)**(l+i)
    return fmpq_poly(c),fmpq(2,n)**3*fmpq(fac[n-l-1],2*n*fac[n+l])
def G(k,g,a):      # Slater integral G^k of the product function g e^{-ar}
    S=prim(g*x**(2+k),a);lo=min(i for i in range(g.degree()+1) if g[i]!=0);h=fmpq_poly([g[i] for i in range(lo,g.degree()+1)]);sh=1-k+lo
    return 2*(S[0]*mom(h,a,sh)-mom(h*S,2*a,sh))
def phiq(d,a):     # 1/r - phi = e^{-ar} q/r
    S=prim(d*x**2,a);T=prim(d*x,a);return S-x*T
one=fmpq_poly([1]);r2=x;c1=fmpq(4);c2=fmpq(1,24)
q1=phiq(one*c1,fmpq(2));q2=phiq(x*x*c2,fmpq(1))
nF=[]
t0=time.time()
for n in range(1,N+1):
    s=fmpq(0)
    for l in range(n):
        p,w=rad(n,l);b=fmpq(2,n)
        dirp=(2*l+1)*w*(mom(p*p*q2,b+1,1)-mom(p*p*q1,b+2,1))
        ex=w*c1*G(l,p,1+fmpq(1,n));a=fmpq(1,2)+fmpq(1,n)
        y=fmpq(l+1,2*l+3)*G(l+1,p*x,a)
        if l: y+=fmpq(l,2*l-1)*G(l-1,p*x,a)
        if bad=='3j' and l==1: y*=fmpq(3,2)
        s+=2*dirp-ex+w*c2*y
    nF.append(fmpq(4,3)*s*n**3)
try:
    B=json.load(open(os.path.join(os.environ['OUT'],'b_shells.json')));m=min(len(B),N)
    eq=sum(1 for i in range(m) if nF[i]==fmpq(*[int(z) for z in (B[i]+'/1').split('/')[:2]])); print("A: shells equal to program B as exact rationals: %d of %d"%(eq,m))
except FileNotFoundError: print("A: no shells of B")
part=sum((v/fmpq(n)**3 for n,v in enumerate(nF,1)),fmpq(0))
def lp(p,c): return sum((arb(z)*arb(fac[i])/arb(c)**(i+1) for i,z in enumerate(p)),arb(0))
P=lambda *c: fmpq_poly([fmpq(z) for z in c]); H=fmpq
q=P(H(3,2),H(9,8))**2; den=4*q+P(0,8,H(1,16)); e16=arb(16).exp()
Bd=arb(H(8,3))*e16*lp((den*P(0,1,H(3,4),H(1,4),H(1,24))).coeffs(),H(1,4))
w=P(0,0,12,9)
Bx=arb(H(4,3))*e16/2*(lp((w*x**2).coeffs(),1-H(3,8))+lp((w*x**4*H(1,384)).coeffs(),H(1,8)))
Bf=Bd+Bx
xs=[H(1,n*n) for n in range(N-K+1,N+1)];V=arb_mat(K,K,[arb(xs[i])**j for i in range(K) for j in range(K)])
rhs=arb_mat(K,1,[arb(z) for z in nF[N-K:]]);co=V.solve(rhs)
Z=[arb(3+2*k).zeta(arb(N+1)) for k in range(K)]
s=arb(part)+sum((co[k,0]*Z[k] for k in range(K)),arb(0))
pr=arb(1)
for z in xs: pr*=arb(z/(H(1,64)-z))
err=(Bf*pr*arb(H(1,64)/(H(1,64)-H(1,(N+1)**2)))*Z[0]).upper()
print("A: N=%d K=%d |F|<=%s error of the tail %s"%(N,K,Bf.str(4),err.str(3)))
print("A: s = %s"%((s+arb(0,err)).str(32)),"s_2 =",sum((nF[i]/fmpq(i+1)**3 for i in range(2)),fmpq(0)),"time %.0f s peak MB %.0f"%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

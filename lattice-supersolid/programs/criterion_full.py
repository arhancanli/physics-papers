"""Program B: the same criterion as criterion_exact.py by other means; the two programs share no code.
 * stars: the full tensor product (C^q)^(2d+1) without any use of symmetry, ordinary spin matrices with square roots, a positive
   vector u and min_k (h u)_k/u_k in double precision. Each ratio is D_k - (sum of at most 4d nonnegative products)/u_k, so its error
   is below 100*2^-53*(|D_k|+sum/u_k) < 1e-10; the program subtracts 1e-8.
 * integrals: gamma = (cos p_1+...+cos p_d)/d as a sum of independent variables. Each cosine is rounded up to a grid of step 1/M, the
   probabilities (Arb, rounded up) are convolved, and the increasing integrand is summed over the resulting law. All terms are
   nonnegative; a factor 1+1e-8 covers rounding. The cell that contains p=0 is treated by hand.       usage: criterion_full.py [case ...]"""
import sys, math, time, numpy as np
from fractions import Fraction
from flint import arb, fmpq, ctx
ctx.prec=80
Q=fmpq
ru=lambda x,k=4: math.ceil(Fraction(x)*10**k)/10**k      # printed upper bounds are rounded up,
rd=lambda x,k=4: math.floor(Fraction(x)*10**k)/10**k     # printed lower bounds down
TABLE=[('S52',Q(5,2),3,Q(13),Q(15,8),[5521,7644,3134,1059,365,64],Q(1,20)),('S3',Q(3),3,Q(10),Q(1),[5188,7608,3671,1248,394,112,17],Q(1,5)),
       ('S4',Q(4),2,Q(9,2),Q(11,40),[3734,7059,5335,2578,997,345,108,27,4],None),('S92',Q(9,2),2,Q(9,2),Q(1,5),[4130,7078,5137,2376,855,268,77,20,4,1],None)]
hi=lambda x: math.nextafter(float(arb(x).upper()),math.inf)
lo=lambda x: math.nextafter(float(arb(x).lower()),-math.inf)
def levels(S,A,B):
    q=int(2*S)+1; m=[S-i for i in range(q)]; P=[-A*x*x+B*x**4 for x in m]; low=min(P); return q,m,[p-low for p in P]
def star_bound(q,m,Pot,J,K,d,iters=350):
    k=2*d; m=np.array([float(x) for x in m]); Pot=np.array([float(x) for x in Pot]); S=m[0]; c=np.sqrt(S*(S+1)-m[1:]*(m[1:]+1))   # c[i]=<m_i|S+|m_{i+1}>
    ax=lambda v,j: v.reshape((1,)*j+(q,)+(1,)*(k-j)); D=ax(Pot,0)/2
    for j in range(1,k+1): D=D+ax(Pot,j)/(2*k)+(K/2)*ax(m,0)*ax(m,j)
    ops=[]
    for j in range(1,k+1):
        w=c.reshape((q-1,)+(1,)*k)*c.reshape((1,)*j+(q-1,)+(1,)*(k-j)); up=[slice(None)]*(k+1); dn=list(up); up[0]=slice(0,q-1); up[j]=slice(1,q); dn[0]=slice(1,q); dn[j]=slice(0,q-1); ops.append((tuple(up),tuple(dn),w))
    def T(u):
        t=np.zeros_like(u)
        for a,b,w in ops: t[a]+=w*u[b]; t[b]+=w*u[a]                     # S+S- and its adjoint
        return t
    u=np.ones((q,)*(k+1)); shift=D.max()+1.; total=sum(ax(np.arange(q),j) for j in range(k+1)).ravel()    # total Z labels the invariant subspaces
    for i in range(iters):
        u=(shift-D)*u+(J/4)*T(u)
        if i%10==9 or i==iters-1: u=(u.ravel()/np.bincount(total,weights=u.ravel())[total]).reshape(u.shape)
    if not u.min()>1e-280: return -math.inf
    return float((D-(J/4)*T(u)/u).min())-1e-8
def product_bound(q,m,P,S,d,v):
    N=sum(x*x for x in v); x=sum((arb(S*(S+1)-m[i+1]*(m[i+1]+1)).sqrt()*v[i]*v[i+1] for i in range(q-1)),arb(0))/N; z=sum((m[i]*v[i]**2 for i in range(q)),Q(0))/N
    return arb(sum((P[i]*v[i]**2 for i in range(q)),Q(0))/N)-d*(x*x+arb(z)**2)
def descend(q,m,P,S,d):                                                   # product vector for the controls: imaginary-time descent
    n=np.array([float(x) for x in m]); p=np.array([float(x) for x in P]); X=np.diag(np.sqrt(float(S*(S+1))-n[1:]*(n[1:]+1))/2,1); X=X+X.T; best=(math.inf,None)
    for s in (.1,.3,.5,.7,.9):
        v=np.exp(-(n-s*float(S))**2); v/=np.linalg.norm(v)
        for _ in range(20000): g=p*v-2*d*(v@X@v)*(X@v)-2*d*((n*v*v).sum())*n*v; v=v-.01*(g-(v@g)*v); v/=np.linalg.norm(v)
        e=(p*v*v).sum()-d*((v@X@v)**2+(n*v*v).sum()**2); best=min(best,(e,tuple(int(round(1e6*abs(y))) for y in v)))
    return list(best[1])
def law(d,M):                                                             # upper bounds for P(sum of rounded cosines = (t+d)/M - d), t = 0,1,...
    a=[arb(fmpq(k-M,M)).acos() if 0<k<2*M else (arb.pi() if k==0 else arb(0)) for k in range(2*M+1)]; w=np.array([hi((a[k]-a[k+1])/arb.pi()) for k in range(2*M)]); p=w
    for _ in range(d-1): p=np.convolve(p,w)
    return p
class Mean:
    def __init__(s,d,M):
        p=law(d,M); t=np.arange(len(p)); u=(d*(2*M-1)-t)/(d*M); keep=(u<1)&(t<len(p)-1); s.p=p[keep]; s.u=u[keep]; s.d=d; h=arb(fmpq(M-1,M)).acos(); s.h=h  # u = 1-gamma of the upper edge
        c=2*d/(1-h*h/12); pi=arb.pi(); s.one=c.sqrt()*(3*pi*h*h/4 if d==3 else pi*h/arb(2).sqrt())/pi**d; s.two=c*(pi/2)*arb(3).sqrt()*h/pi**3
    def __call__(s,f): return arb(float((s.p*f(1-s.u,s.u)).sum()))*(1+arb(10)**-8)
def run(S,d,A,B,v,temps,mean,iters=350):
    q,m,P=levels(S,A,B); X2=lambda i:S*(S+1)-m[i]*(m[i]+1)                 # |<m_i+1|S+|m_i>|^2
    W=[((X2(i)*(P[i-1]-P[i]) if i else 0)+((S*(S+1)-m[i]*(m[i]-1))*(P[i+1]-P[i]) if i<q-1 else 0))/2 for i in range(q)]; prod=product_bound(q,m,P,S,d,v or descend(q,m,P,S,d))
    sb=lambda Pot,J,K: star_bound(q,m,Pot,J,K,d,iters); L=[sb(P,1.,.5),sb(P,.5,1.),sb(P,1.3,1.),sb(P,1.2,1.4),sb([p-w/10 for p,w in zip(P,W)],1.,1.)]; out=[]
    print('  star bounds',['%.6f'%rd(x,6) for x in L],'product energy %.6f'%ru(hi(prod),6))
    for T in temps:
        e=prod+arb(T)*arb(q).log(); cm,am=(2*(L[0]-e))/d,(2*(L[1]-e))/d; aM,s,w=(e-L[2])/d*10/3,(e-L[3])/d*5,(e-L[4])*10
        if not (cm>0 and am>0): print('  T=%s: lower bound for c or a not positive (%.4f, %.4f)'%(T,rd(lo(cm)),rd(lo(am)))); out.append(math.inf); continue
        ws,ss=hi(w),hi(s); th=arb(T)/(2*d)*(mean(lambda g,u:g/u)+mean.two) if T else arb(0)
        Iz=aM.sqrt()/2*(mean(lambda g,u:g*np.sqrt((1+g)/u))+mean.one*arb(2).sqrt())+th; Ix=mean(lambda g,u:g*np.sqrt((ws/(8*d)+(1+g)*ss/8)/u))+mean.one*(arb(ws)/(8*d)+arb(ss)/4).sqrt()+th; r=Iz/cm+2*Ix/am
        print('  T=%s: c>=%.4f a>=%.4f a<=%.4f a+2c<=%.4f W<=%.4f I_z<=%.4f 2I_x<=%.4f r<=%.4f'%(T,rd(lo(cm)),rd(lo(am)),ru(hi(aM)),ru(ss),ru(ws),ru(hi(Iz)),ru(hi(2*Ix)),ru(hi(r)))); out.append(hi(r))
    return out
if __name__=='__main__':
    t0=time.time(); means={3:Mean(3,1500),2:Mean(2,20000)}; good=True; pick=sys.argv[1:]
    for name,S,d,A,B,v,T in TABLE:
        if pick and name not in pick: continue
        print('case S=%s d=%d A=%s B=%s'%(S,d,A,B),flush=True); r=run(S,d,A,B,v,[Q(0)]+([T] if T else []),means[d]); good&=max(r)<1; print('  PASS' if max(r)<1 else '  FAIL'); print('    %.0f s'%(time.time()-t0),file=sys.stderr)
    if not pick:
        for A,B in ((0,0),(1,0),(-1,0),(12,2),(13,Q(3,2))):
            print('control S=5/2 d=3 A=%s B=%s'%(A,B)); r=run(Q(5,2),3,Q(A),Q(B),None,[Q(0)],means[3],200); good&=r[0]>=1; print('  refused, as it must be' if r[0]>=1 else '  ACCEPTED: PROGRAM IS WRONG')
        name,S,d,A,B,v,T=TABLE[0]; print('control: right case with an unconverged vector (5 iterations)'); r=run(S,d,A,B,v,[Q(0)],means[3],5); good&=r[0]>=1; print('  refused, as it must be' if r[0]>=1 else '  ACCEPTED: PROGRAM IS WRONG')
    print('RESULT criterion_full:','VERIFIED' if good else 'FAILED'); sys.exit(0 if good else 1)

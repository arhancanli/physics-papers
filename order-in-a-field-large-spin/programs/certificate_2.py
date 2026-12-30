# certificate_2.py: the condition of Proposition 9.4 once more, with other means: ball arithmetic (python-flint, 80 bits, outward rounding),
# G_0 from the Gamma function (case S) or from 6000 return probabilities (case R), the lattice sums N_2, N_j as Fourier sums on a finite torus of momenta
# (double precision with an allowance of 1e-9; these sums are never smaller than the exact ones), all costs as powers of 2, gamma_1 chosen by the program.
# usage: python3 -I certificate_2.py [control | one S 100 57/100 32/100 1/125 25/100]
import sys, os, math, itertools
import numpy as np
from flint import arb, ctx
ctx.prec=80; A_=arb; F=float
UP=lambda x:A_(x.upper()); LO=lambda x:A_(x.lower())
def lg(x): x=x if isinstance(x,arb) else A_(x); return x.log()/A_(2).log()
def p2(x): return (x*A_(2).log()).exp()
def num(x): a,b=x.split('/'); return A_(int(a))/int(b)
top=lambda L:max(L,key=lambda t:F(t.upper()))
class Geometry:
    def __init__(s,case,p):
        s.S=case=='S'; al=[d for d in itertools.product((-1,0,1),repeat=3) if any(d)]
        s.nu=6 if s.S else 26; s.RB,N=(13,60) if s.S else (9,44); k=2*np.pi*np.arange(N)/N; c=np.cos(k)
        if s.S:
            s.M=2*p; s.zsup=s.zinf=A_(6); s.J=2*(c[:,None,None]+c[None,:,None]+c[None,None,:])
            s.G0=A_(6).sqrt()/(32*A_.pi()**3)*(A_(1)/24).gamma()*(A_(5)/24).gamma()*(A_(7)/24).gamma()*(A_(11)/24).gamma()/6      # Watson's integral
        else:
            n=(p+1)//2; s.M=n**3; odd=p%2; bs=A_(1)/2 if odd else (1+A_(1)/n)/2; s.b=bs; f=1+2*c+2*F(bs.upper())*np.cos(2*k)
            s.J=f[:,None,None]*f[None,:,None]*f[None,None,:]; s.zsup=(3+2*bs)**3; s.zinf=A_((2*p+1)**3-1)/s.M if odd else 64-A_(1)/s.M      # partners counted exactly
            t0,t1=A_(1),A_(1)/3; S_=t0+t1**3; NN=6000
            for m in range(2,NN+1): t0,t1=t1,((2*m-1)*t1/3+(m-1)*t0/3)/m; S_+=t1**3
            s.G0=UP((S_+(A_(3)/(4*A_.pi())).sqrt()**3*2/A_(NN).sqrt()*A_('1.0001'))/27)      # return probability of a line <= (3/(4 pi m))^(1/2)+3^-m
        s.w=1/N**3; s.e={t:np.exp(1j*k*t) for t in range(-s.RB-1,s.RB+2)}
        s.dist=(lambda t:sum(map(abs,t))) if s.S else (lambda t:max(map(abs,t))); s.vol=lambda r:(4*r**3+6*r*r+8*r+3)//3 if s.S else (2*r+1)**3
        s.one=s.sums([(0,0,0)]); s.pair={t:s.sums([(0,0,0),v]) for t,v in ((1,(0,0,1)),(2,(0,1,1)),(3,(1,1,1)))}
        s.ball={}; s.two={}; s.six=[]
        for r in range(1,s.RB+1):
            B=[t for t in itertools.product(range(-r,r+1),repeat=3) if s.dist(t)<=r]; assert len(B)==s.vol(r)
            s.ball[r]=s.sums(B) if s.S else s.cube(2*r+1)
            if s.S and r<=4: U=set(B)|{(a+1,b,c_) for a,b,c_ in B}; s.two[r+1]=(s.sums(sorted(U)),len(U))
        s.block=s.sums(list(itertools.product((0,1),repeat=3)))
        if s.S: s.six=[s.sums([(0,0,0),(1,0,0)]+[(u,)+v for u,v in zip(ch,((1,0),(-1,0),(0,1),(0,-1)))]) for ch in itertools.product((0,1),repeat=4)]
    def sums(s,B):          # mean over all momenta of |D|^4 and of |D|^4 J, D = mean over B of e^(ip.y)
        d=0
        for t in B: d=d+s.e[t[0]][:,None,None]*s.e[t[1]][None,:,None]*s.e[t[2]][None,None,:]
        a=(np.abs(d)/len(B))**4*s.w; x=F(a.sum()); return A_(x*(1+1e-9)+1e-15),A_(F((a*s.J).sum())+30e-9*x+1e-15)
    def cube(s,m):          # the same for a cube of m^3 cells: product of three one-dimensional sums
        k=[m-abs(y) for y in range(-m+1,m)]; c=[sum(a*b for a,b in zip(k,k[e:])) for e in (0,1,2)]; q=A_(m)**4
        return (c[0]/q)**3,((c[0]+2*c[1]+2*s.b*c[2])/q)**3
L_,Q0=30,75
def q(g):
    a=1-A_(2211)/1000*g; b=1-2*g; r=A_(0); den=2*(1+A_(2).sqrt())
    if a>0: r=a*a/4
    if b>0 and (b*b/den).lower()>r.lower(): r=b*b/den
    return r
def evaluate(G,th,X,gam,half=False,big=False):
    M=A_(G.M); eta=A_(2)**-10; nu=G.nu; S=G.S; G0=G.G0*(A_(115)/100 if big else 1)
    def phi(t):
        d=(A_(3)*t/(2*M)).sqrt(); e0=1+4*t/M+2*(th+d)*d
        return (X*e0).sqrt() if S else (X*(125*e0/G.zinf+(13+6*G.b)**3/G.zinf**2)).sqrt()
    t=A_(1)
    for _ in range(80): t=UP(phi(t))
    t=UP(t*A_('1.00001')); assert phi(t)<t; d=UP((A_(3)*t/(2*M)).sqrt()); tb=t/M
    assert (1+2*d*th/(1-th*th)).sqrt()*5/4<X*G.zinf and A_(5)/4/G.zinf<X
    lo,hi=F((-th-d).lower()),F(d.upper()); ed=[lo+(hi-lo)*j/60 for j in range(61)]; ed[0]-=1e-12; ed[-1]+=1e-12; worst=None
    for za,zb in zip(ed[:-1],ed[1:]):
        a1=A_(max(abs(za),abs(zb))); a2=A_(0. if za<=0<=zb else min(abs(za),abs(zb))); m2=LO(1-a1*a1-3*tb); assert m2>0
        e0=1+4*tb+2*a1*d; e1=1-2*a2*a2; e1=e1 if e1>0 else A_(0); Mt=lambda f:UP((X*(G.zsup*e0*f[0]+e1*f[1])).sqrt())
        def P(f,n,sg,g=None):
            x=LO(q((1+eta)*gam if g is None else g)*m2*M/(Mt(f)+A_(zb if sg>0 else -za)/n)); return UP((-(x/2 if half else x)).exp())
        eps=UP((2*(Mt(G.one)+A_(zb))/m2-1)/M); nw=240; us=[gam+(A_(1)/2-gam)*j/nw for j in range(nw+1)]; Ps=[P(G.one,1,1,u+eta*gam) for u in us]; acc=A_(0); lay=[acc]; best=None
        for j in range(nw): acc=UP(acc+Ps[j+1]*(us[j]**-2-us[j+1]**-2)); lay.append(acc)
        for j in range(20,nw,2):
            if not us[j]>A_(1)/8: continue
            u=2*us[j]-1; C2=((1+u)**-2-1+2*u)/(u*u); rho=-(3*u+2*u*u)/(1+u)**2; rho=rho if rho>2 else A_(2)
            a0=UP((1+eta)**2*(1+eps*(C2+(1+u)**-2)+2*(eps*(rho*rho*eps+9*Ps[j])).sqrt())+A_(2)**(-2*L_)+(us[j]**-2*Ps[j]+lay[j])/m2); best=a0 if best is None or a0.upper()<best.upper() else best
        main=UP(G0*best+(0 if S else eta)); lk=UP(-lg(gam*gam*m2)); lG=UP(lg(G0)); lO=L_+lg(M); D=8*G.zsup*M; T=[]; assert p2(lk/2-lO)<eta
        mu=lambda K:max(max(1,i)*max(1,K-1-i) for i in range(K)); V=lambda k:lg(8*D*k*k)
        def k0(p,K): b=LO(-lg(p)); assert b>5*K+10,'too few bits'; return int(math.ceil(F(b)/2))+Q0+14*(K-1)
        def second(K,k): return lk+lg(A_(K*K*mu(K)))+1+2*(K-1)*V(k+2)+lg(4*D*(k+1)**2)-2*(k-1)
        def chain(K,N,p,ns,sg):
            k=k0(p,K); f=A_(0) if sg>0 else -2*(2+lO); g=2*lO if sg>0 else f; c=lg(A_(N*mu(K)))+lk+lG
            T.append(UP(p2(c+lg(A_(K))+(K-1)*V(k+1)+f+lg(p))+p2(c+lg(A_(ns))+g+second(K,k))))
        def start(K,p,sg):
            k=k0(p,K); br=G.vol(K); c=lg(A_(br*mu(K))); T.append(UP(p2(c+lg(A_(K))+(K-1)*V(k+1)+(lg(1+eta) if sg>0 else lk/2-2-lO)+lg(p))+p2(c+lg(A_(br))+second(K,k))))
        for sg in (1,-1):
            f=A_(1) if sg>0 else p2(-2*(2+lO)); pr={t_:P(G.pair[t_],2,sg) for t_ in (1,2,3)}; pm=pr[1] if S else top(pr.values())
            T.append(UP(A_(8*(16 if S else 54))/3*G0*p2(lk)*P(G.one,1,sg)*f)); chain(2,4*(nu-1),2*(6*pr[1]+12*pr[2]+8*pr[3]),2*(nu-1),sg); chain(2,96 if S else 1360,2*pm,48 if S else 832,sg)
            if S: T.append(UP(4*G0*p2(lk)*pr[1]*f))
            chain(3,3*nu*nu,sum((P(f6,6,sg) for f6 in G.six),A_(0)) if S else P(G.block,8,sg),nu*nu,sg)
            for r in range(2,61):
                n=G.vol(r-1); br=G.vol(r); pb=P(G.ball[r-1],n,sg) if r-1<=G.RB else P((A_(1)/n,G.zsup/n),n,sg); pu=P(G.two[r][0],G.two[r][1],sg) if r in G.two else pb; j=len(T)
                chain(2*r,nu*br*br*r,2*pb,br*br,sg); chain(2*r+1,nu//2*br*br*(2*r+1),pu,br*br,sg); start(r,pb,sg)
                if r>=40: assert UP(lg(sum(T[j:],A_(0))))<-4*r-60,'large r'
        T+=[UP((1+eta)*P(G.one,1,1)),p2(lG+lk-4-2*lO),p2(lk/2-2-lO),p2(A_(-100))]
        s=UP(sum((x.sqrt() for x in T),A_(0))); v=UP((main.sqrt()+s)**2/X)
        if worst is None or v.upper()>worst[0].upper(): worst=(v,main,s)
    return worst,t,d,3*tb
def rows(): return [x.split() for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.txt')) if x.strip() and x[0]!='#']
def show(row,ctl=''):
    try:
        w,t,d,e=evaluate(Geometry(row[0],int(row[1])),*map(num,row[2:5]),half=ctl=='q',big=ctl=='G0')
    except AssertionError as x: print(' '.join(row),ctl,'| a condition is violated:',str(x) or 'inequality',flush=True); return False
    print(' '.join(row),ctl,'| A/X <= %.5f | tau <= %.4f, d <= %.5f, 3 tau/M <= %.6f | main term %.5f, roots of all rare costs %.1e'%tuple(F(x.upper()) for x in (w[0],t,d,e,w[1],w[2])),flush=True); return bool(w[0]<1)
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else ''
    if mode=='one': sys.exit(0 if show(sys.argv[2:8]) else 1)
    if mode=='control':
        R=rows(); s0,r13,r14=R[0],R[4],R[5]
        C=[(s0,'q'),(s0,'G0'),(['S','85']+s0[2:],''),(s0[:3]+['25/100']+s0[4:],''),(s0[:2]+['7/10']+s0[3:],''),(r13,'q'),(r14,'G0'),(['R','11']+r13[2:],''),(r14[:2]+['7/10']+r14[3:],'')]
        print('controls: q = exponent of the tail bound halved, G0 = Green function 15 per cent larger, others: M, X or theta outside the proved range'); bad=[c for c in C if show(*c)]
        print('RESULT CONTROLS REFUSED' if not bad else 'RESULT BAD: a control was accepted')
    else:
        ok=[show(r) for r in rows()]; print('RESULT PASS' if all(ok) and len(ok)==12 else 'RESULT BAD')

#!/usr/bin/env python3
"""Program 1.  usage: prog1.py CERT.json | villain B | perimeter BETA B     (exit 0: accepted, 1: refused)
Ball arithmetic (Arb) for (Q), for the logarithms and for the constants; walks in position space (areas_pos). Sums of walk weights are in double
precision with the allowance ALLOW*(1+6 tau)^l for every C_l and A_l/l^2."""
import json,sys,itertools
from fractions import Fraction as Fr
from math import comb,factorial,lgamma,pi,exp
import numpy as np
from flint import arb,ctx,fmpq
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from areas_pos import areas
ctx.prec=160; ALLOW=1e-12; L=100; R=3
class Refused(Exception): pass
def need(c,msg):
    if not c: raise Refused(msg)
B=lambda x:(lambda f:arb(fmpq(f.numerator,f.denominator)))(Fr(x))
up=lambda x:float(x.upper())*(1+1e-15)+1e-300 if x>0 else float(x.upper())+1e-300
dn=lambda x:float(x.lower())*(1-1e-15) if x>0 else float(x.lower())-1e-300
def positive(beta,X,N=60):
    """(Q): lower bound of q(t)=1+2 sum X_n I_0(beta)/I_n(beta) cos nt by bisection of [0,pi]; tail: X_{n+1}/X_n <= exp(-u_min(n+1/2)) and I_n/I_{n+1} <= 1+2(n+1)/beta,
    so the terms fall faster than 2^-n from n=N on"""
    I0=arb(B(beta)).bessel_i(0); c=[(n,2*X(n)*I0/B(beta).bessel_i(n)) for n in range(1,N+2)]
    need(up(c[-1][1])<1e-15 and up(c[-1][1]/c[-2][1])<.5,'(Q) tail'); tail=2*up(c[-1][1]); c=c[:-1]; M2=sum(up(v)*n*n for n,v in c)*(1+1e-12)
    P=arb.pi(); todo=[(j,6) for j in range(64)]; low=9.; cnt=0
    while todo:
        j,k=todo.pop(); cnt+=1; t=P*(2*j+1)/2**(k+1); h=pi/2**(k+1)*(1+1e-12); q=arb(1); s1=arb(0)
        for n,v in c: s,co=(t*n).sin_cos(); q+=v*co; s1-=v*n*s
        need(dn(q)-tail>0,'(Q) q(t) is not positive near t = %.4f (value %.2e)'%(float(t.mid()),float(q.mid())))
        b=dn(q)-max(abs(up(s1)),abs(dn(s1)))*h-M2*h*h/2-tail
        if b>.3*dn(q): low=min(low,b)
        else: need(k<30,'(Q) bisection too deep'); todo+=[(2*j,k+1),(2*j+1,k+1)]
    print('(Q) q(t) >= %.2e for all t (%d intervals)'%(low,cnt)); return low
def plaquettes(psi,l,d,e):
    """(P): -psi(S(c)) >= sum l + sum d - sum e for all sign patterns with entries in {-R..R}; larger entries follow because every term of S is monotone"""
    m=9.; n=0
    for c in itertools.product(range(-R,R+1),repeat=4):
        if not any(c): continue
        S=0; v=0.; n+=1
        for i in range(4):
            x,y=c[i],c[(i+1)%4]; S+=(x+y)**2; v+=l[abs(x)]
            if x*y>0: v+=d[abs(x),abs(y)]
            if x*y<0: v-=e[abs(x),abs(y)]
        s=-psi(S)-v; m=min(m,s); need(s>1e-9,'(P) fails for the plaquette %s, slack %.2e'%(c,s))
    print('(P) %d patterns, smallest slack %.2e'%(n,m))
def vertices(al2,al,l,d,e,P0,C1,tau,RV=9,X=60):
    """(V): log H + (1/2) sum [al2 r^2+6 l(r)-P0 r-log r!] - (al/2) sum D^2 + sum d - sum e >= 0 ; al2=B0-6al (lower), al,P0 (upper bounds)"""
    ax=[(x,y) for x in range(-RV,RV+1) for y in range(x,RV+1)]; by={}
    for i in range(len(ax)):
        for j in range(i,len(ax)): by.setdefault(sum(ax[i])+sum(ax[j]),[]).append((i,j))
    lg=[lgamma(x+1) for x in range(9*X)]; cl=lambda r:min(r,R)
    one=lambda r:.5*(al2*r*r+6*l[cl(r)]-P0*r-lg[r]) if r else 0.
    g=[one(abs(x))+one(abs(y))-al/2*(x+y)**2 for x,y in ax]
    pair=lambda x,y: 0. if x*y==0 else (d[cl(abs(x)),cl(abs(y))] if x*y<0 else -e[cl(abs(x)),cl(abs(y))])
    T=np.array([[sum(pair(x,y) for x in p for y in q) for q in ax] for p in ax]); G=np.array(g); K=np.array([abs(x)+abs(y) for x,y in ax])
    n=0; ex=0; m=9.; TT=np.array(lg)
    for s in sorted(by):
        if -s not in by: continue
        Pq=np.array(by[-s])
        for i,j in by[s]:
            q=Pq[Pq[:,0]>=j]
            if not len(q): continue
            v=G[i]+G[j]+T[i,j]+G[q[:,0]]+G[q[:,1]]+T[q[:,0],q[:,1]]+T[i,q[:,0]]+T[i,q[:,1]]+T[j,q[:,0]]+T[j,q[:,1]]; k=(K[i]+K[j]+K[q[:,0]]+K[q[:,1]])//2; w=v+TT[k]; n+=len(q)
            for z in np.where(w<.02)[0]:
                k0=int(k[z])
                if k0==0: n-=1; continue
                c=[ax[i],ax[j],ax[q[z,0]],ax[q[z,1]]]
                if k0==1: need(abs(v[z]+(0 if any(p[0]*p[1]<0 for p in c) else C1))<1e-9,'(V) single passage'); continue     # equality by definition of p and tau
                poly=[1]                                        # rook numbers of the straight pairs
                for a,b in c:
                    if a*b<0: a,b=abs(a),abs(b); st=[comb(a,t)*comb(b,t)*factorial(t) for t in range(min(a,b)+1)]; poly=[sum(poly[y]*st[t-y] for y in range(len(poly)) if 0<=t-y<len(st)) for t in range(len(poly)+len(st)-1)]
                H=sum((1-B(tau))**t*poly[t]*factorial(k0-t)*B(tau)**(k0-t) for t in range(len(poly))); val=v[z]+dn(H.log()); ex+=1; m=min(m,val); need(val>1e-9,'(V) fails for the vertex %s, slack %.2e'%(c,val))
            ok=w>=.02
            if ok.any(): m=min(m,w[ok].min())
    # one flow >= RV+1: d>=0 is dropped; e(r,r')<=(l(r)+l(r'))/2+em/24 and a link has at most 6 perpendicular partners, so 3 sum l - sum e >= -em;
    # D_mu^2<=(r+r')^2, H>=k!; dynamic programming over the four axes in t=sum of |flows|
    em=24*max(0.,max(v-(l[i]+l[j])/2 for (i,j),v in e.items())); need(min(d.values())>=0 and min(e.values())>=0,'(V) credits'); f=[.5*(al2*r*r-P0*r-lg[r]) for r in range(X+1)]
    F=np.full(2*X+1,1e9); Fb=np.full(2*X+1,1e9)
    for r in range(X+1):
        for t in range(X+1):
            y=f[r]+f[t]-al/2*(r+t)**2; F[r+t]=min(F[r+t],y)
            if max(r,t)>RV: Fb[r+t]=min(Fb[r+t],y)
    conv=lambda a,b:np.array([min(a[j]+b[t-j] for j in range(max(0,t-len(b)+1),min(t,len(a)-1)+1)) for t in range(len(a)+len(b)-1)])
    D=conv(conv(conv(F,F),F),Fb); big=min(D[t]+lg[max((t+1)//2,1)] for t in range(2*RV+2,len(D)))-em; need(big>0,'(V) large flows %.2f'%big)
    dl=al2-2*al; need(dl>0,'(V) needs B0 > 8 al'); far=.5*(dl*(X+1)**2-P0*(X+1))-7*P0*P0/(8*dl)-em; need(far>0 and X+1>P0/dl,'(V) very large flows')
    print('(V) %d vertices with flows <= %d (%d exact sums), smallest slack %.2e; larger flows: %.2f, %.2f'%(n,RV,ex,m,big,far))
class Walks:
    """C_l, A_l for l<=L with allowances, tail C_l <= S' (1+6 tau)^l, S'=8 S (1+6 tau)^(2-L), and the power series V=1+W(sV)"""
    def __init__(s,tau,p,scale=1.,area=True):
        A,C,S=areas(tau,L,area=area); s.g=1+6*tau; s.S=8*S*(1+1e-9)*s.g**(2-L); C=C*scale
        need(abs(C[4]/(48*tau**4)-1)<1e-10,'the number of closed walks of length 4 is wrong: %.6f, expected 48 tau^4 = %.6f'%(C[4],48*tau**4))
        l=np.arange(L+1.); even=(l>3)&(l%2==0); s.C=np.where(even,C+ALLOW*s.g**l,0.); s.A=np.where(even,A+ALLOW*l*l*s.g**l,0.); s.p=p; s.q=p*s.g; s.l=l
    def W(s,y): x=s.q*y; return 9e9 if x>=1 else (s.C*(s.p*y)**s.l).sum()*(1+1e-12)+s.S*x**(L+2)/(1-x*x)
    def V(s,z=1.):
        """a number V with 1+W(zV)<=V, hence an upper bound of the power series at z"""
        v=1.
        for _ in range(4000):
            n=1+s.W(z*v)
            if n>1.5: return None
            if n-v<1e-14: break
            v=n
        v=n+1e-11; return v if 1+s.W(z*v)<=v else None
    def K(s):
        v=s.V(); need(v is not None,'the equation V = 1+W(V) has no solution: growth p(1+6 tau) = %.4f is too large'%s.q); need(s.V(1.0005) is not None,'no room for s>1')
        k1=(s.A[4:]*(s.p*v)**s.l[4:]/s.l[4:]).sum()*(1+1e-12); n=np.arange(L+2,60000,2.); k2=(s.S*np.exp(n*np.log(s.q*v))*n**3/1536).sum()*(1+1e-9); need((s.q*v)**60000*60000**4<1e-30,'tail'); return v,k1,k2
def massless(cert,scale=1.):
    c=json.load(open(cert)); beta=Fr(c['beta']); a=Fr(c['a']); u=[Fr(z) for z in c['u']]; eta=[Fr(z) for z in c['eta']]; um=max(u); print('beta',beta,' a',a,' 8 a u_max = %.4f'%(8*a*um))
    need(sum(eta)==1 and min(eta)>0 and min(u)>0,'weights'); need(8*a*um<1,'8 a u_max >= 1')
    lb=[Fr(0)]+[Fr(z) for z in c['l']]; db={(int(k[0]),int(k[1])):Fr(v) for k,v in c['d'].items()}; eb={(int(k[0]),int(k[1])):Fr(v) for k,v in c['e'].items()}
    sym=lambda t:{**t,**{(j,i):v for (i,j),v in t.items()}}; lf=[float(z) for z in lb]; df={k:float(v) for k,v in sym(db).items()}; ef={k:float(v) for k,v in sym(eb).items()}
    positive(beta,lambda n:sum((B(h)*(-B(z)*n*n/2).exp() for z,h in zip(u,eta)),arb(0)))
    P=arb.pi(); k=2*P*P*B(a)**2; B0=4*P*P*B(a); al=2*k*B(um); memo={}
    def psi(S):
        if S not in memo: memo[S]=up(sum((B(h)*(k*S*B(z-um)).exp() for z,h in zip(u,eta)),arb(0)).log())
        return memo[S]
    plaquettes(psi,lf,df,ef); C1=al-B(db[1,1]); tau=up(C1.exp()); P0=B0-6*al+6*B(lb[1]); p=up((-P0).exp()); vertices(dn(B0-6*al),up(al),lf,df,ef,up(P0),up(C1),tau)
    w=Walks(tau,p,scale); v,k1,k2=w.K(); bb=float(sum(h/z for z,h in zip(u,eta)))*(1+1e-14); ub=float(sum(h*z for z,h in zip(u,eta)))*(1+1e-14); y=4*pi*pi*bb*(k1+k2)*(1+1e-12)
    print('p %.6f tau %.6f growth %.6f V %.6f  C_4 %.6f C_6 %.4f  A_4 %.6f A_100 %.6e'%(p,tau,w.q,v,w.C[4],w.C[6],w.A[4],w.A[100])); print('4 pi^2 K E(1/u) <= %.5f (walks up to %d: %.5f)'%(y,L,4*pi*pi*bb*k1)); need(y<1,'criterion %.4f is not below 1'%y); print('kappa >= %.4f'%((1-y**.5)**2/ub))
def loops(b,area):
    """constant coupling: energy bound |zeta|^2/12 - sum D^2/192 ; p=exp(-B/12), tau=exp(B/96), B=2 pi^2 b"""
    X=2*arb.pi()**2*B(b); z3={(i,j):0. for i in (1,2,3) for j in (1,2,3)}; C1=X/96; tau=up(C1.exp()); p=up((-X/12).exp()); vertices(dn(X/12),up(C1),[0.]*4,z3,z3,up(X/12),up(C1),tau); return Walks(tau,p,1.,area)
def villain(b):
    w=loops(b,True); v,k1,k2=w.K(); y=4*pi*pi*float(Fr(b))*(k1+k2)*(1+1e-12); print('b %s growth %.6f V %.6f  4 pi^2 K b <= %.5f'%(b,w.q,v,y)); need(y<1,'criterion %.4f is not below 1'%y); print('kappa >= %.4f'%(float(Fr(b))*(1-y)))
def perimeter(beta,b):
    positive(beta,lambda n:(-arb(n*n)/(2*B(b))).exp()); w=loops(b,False); best=None; fb=float(Fr(b))
    for a in np.arange(.002,.12,.001):
        v=w.V(exp(a)*(1+1e-14))
        if v is None: break
        if v-1>a: continue
        # sum_l R_l e^{al} l^3 <= sup_l(l^3 t^-l) * (V(t e^a)-1), split at l=L with exact coefficients R_l by Lagrange inversion
        for t in (1.002,1.005,1.01,1.02,1.03,1.05,1.08,1.12,1.16,1.2,1.25):
            vt=w.V(exp(a)*t)
            if vt is None: break
            n=np.arange(L+1,20000.); tail=(n**3*np.exp(-n*np.log(t))).max()*(vt-1); head=(w.R()*np.exp(a*w.l)*w.l**3).sum(); K=3/2048*(head+tail)*(1+1e-9); c=.2527310101*(1/(2*fb)+2*pi*pi*K)
            if best is None or c<best[0]: best=(c,a,v)
    need(best is not None,'no a with V(e^a) <= 1+a: growth %.4f'%w.q); print('beta %s b %s growth %.6f  a %.3f V(e^a)-1 %.5f  c <= %.4f'%(beta,b,w.q,best[1],best[2]-1,best[0]))
def Rl(s):
    if hasattr(s,'_R'): return s._R
    w=s.C*s.p**s.l; w[0]=1.; r=np.zeros(L+1)
    for n in range(1,L+1):                                      # R_n=[z^n](1+W)^(n+1)/(n+1)
        f=np.zeros(n+1); f[0]=1; i=np.arange(1,n+1)
        for k in range(1,n+1): j=i[:k]; f[k]=(((n+1)*j-(k-j))*w[j]*f[k-j]).sum()/k
        r[n]=f[n]/(n+1)
    s._R=r*(1+1e-9)+1e-15; return s._R
Walks.R=Rl
if __name__=='__main__':
    v=sys.argv[1:]; scale=1.
    if '--altered-count' in v: v.remove('--altered-count'); scale=1.02
    try:
        if v[0]=='villain': villain(v[1])
        elif v[0]=='perimeter': perimeter(v[1],v[2])
        else: massless(v[0],scale)
        print('RESULT program 1: ACCEPTED',*[z.split('/')[-1] if 'json' in z else z for z in v])
    except Refused as r: print('RESULT program 1: REFUSED:',r); sys.exit(1)

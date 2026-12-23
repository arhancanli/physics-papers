"""Program 3, written separately from programs 1 and 2 (reads only the certificate and the output of walks3, vertex3, count3). python -I -B prog3.py BINDIR CERT N
Everything between the certificate and the criterion is in ball arithmetic (Arb); the walk sums are positive sums with a PROVED rounding bound."""
import sys,json,subprocess,itertools
from fractions import Fraction as Fr
from math import lgamma,comb
from flint import arb,ctx,fmpq
ctx.prec=200
bd,cert,N=sys.argv[1:4]; betaover=sys.argv[4] if len(sys.argv)>4 else None
q=lambda x:(lambda f:arb(fmpq(f.numerator,f.denominator)))(Fr(x)); pi=arb.pi()
import math
def up(x): v=float(x.upper()); return math.nextafter(math.nextafter(v,math.inf),math.inf)
def dn(x): v=float(x.lower()); return math.nextafter(math.nextafter(v,-math.inf),-math.inf)
def bes(n,b,K=70):                        # own series for I_n(b), remainder < last term (ratio<1/2)
    t=(b/2)**n/arb(math.factorial(n)); s=arb(0)
    for k in range(K): s+=t; t=t*(b/2)**2/((k+1)*(n+k+1))
    return s+arb(0,up(2*t))
def positive(beta,X,Xratio,Nn=60,M=6000):
    b=q(beta); I=[bes(n,b) for n in range(Nn+3)]; c=[None]+[2*X(n)*I[0]/I[n] for n in range(1,Nn+2)]
    r=up(Xratio(Nn+1)*(2*(Nn+2)+b)/b)      # I_n/I_{n+1}<=(2(n+1)+b)/b ; the product with exp(-umin(n+1/2)) decreases in n (checked below)
    umin=-(Xratio(1).log()-Xratio(0).log()); assert up((-umin).exp()*(2*(Nn+3)+b)/(2*(Nn+2)+b))<1 and r<.5
    tail=2*up(c[Nn+1]); M2=up(sum((c[n]*n*n for n in range(1,Nn+1)),arb(0))); h=up(pi/(2*M)); low=1e9; at=0
    for j in range(M):
        t=pi*(2*j+1)/(2*M); s1,c1=t.sin_cos(); z=arb(1); d=arb(0); cs,sn=arb(1),arb(0)
        for n in range(1,Nn+1): cs,sn=cs*c1-sn*s1,sn*c1+cs*s1; z+=c[n]*cs; d-=c[n]*n*sn
        v=dn(z)-max(abs(up(d)),abs(dn(d)))*h-M2*h*h/2*(1+1e-12)-tail
        if v<low: low=v; at=float(t.mid())
        if v<=0: return False,v,at
    return True,low,at
def walks(tau):
    o=subprocess.run([bd+'/walks3',N,'100',tau.hex()],capture_output=True,text=True).stdout.split('\n'); C={};A={};S=None
    for z in o:
        w=z.split()
        if len(w)==3: C[int(w[0])]=float.fromhex(w[1]); A[int(w[0])]=float.fromhex(w[2])
        elif len(w)==2: S=float.fromhex(w[1])
    # proved: at most 7 roundings a step on each path, 720 in all: relative error of sums of nonnegative terms < 1.0e-13; signed moments: error <= 1.0e-13*sum weight*(h1 h2)^2 <= 1e-13*C_l*l^4/16
    e=arb('1.0e-13'); g=1+6*arb(tau); CC={l:arb(C[l])*(1+2*e) for l in C if C[l]>0}; AA={l:arb(A[l])*(1+2*e)+2*e*arb(C[l])*l**4/16 for l in CC}
    ex={}
    for z in open(bd+'/count.txt'): l,c,n,a=map(int,z.split()); x=ex.setdefault(l,[arb(0),arb(0)]); x[0]+=n*arb(tau)**c; x[1]+=a*arb(tau)**c
    m=max(max(abs(float((x[0]/arb(C[l])).mid())-1),abs(float((x[1]/arb(A[l])).mid())-1)) for l,x in ex.items()); print('   exact integer counts l=4..20 against the double sums: largest relative difference %.1e'%m); assert m<1e-12
    return CC,AA,arb(S)*(1+arb('1e-9')),g,ex   # S: a plain sum of 8*N^4 squares, relative error < 8*N^4*2^-53 < 1e-9
def finish(tau,p,name,crit):
    C,A,S,g,ex=walks(tau); p=arb(p); G=p*g
    def W(y,k=0,area=False):               # sum l^k C_l p^l y^l with the tail C_l<=S g^(l-100), l>100 ; area: sum A_l/l p^l y^l, tail C_l l^3/1536
        x=G*y; assert up(x)<1; t=arb(0)
        for l in C: t+=(A[l]/l if area else C[l]*l**k)*(p*y)**l
        kk=3 if area else k; s=arb(0); n=102
        while n<30000: s+=arb(n)**kk*x**(n-100); n+=2
        rr=up(x*x*(1+arb(2)/30000)**4); s+=arb(30000)**kk*x**(30000-100)/(1-arb(rr)); return t,S*(p*y)**100*s/(1536 if area else 1)
    def solve(z):                          # verified V: 1+W(zV)<=V
        v=1.
        for _ in range(400):
            if up(G*z*v)>=1: return None
            a,b=W(z*v); n=up(1+a+b)
            if n>1.6: return None
            if n-v<1e-13: break
            v=n
        v=n+1e-9; a,b=W(z*v); return v if up(1+a+b)<=v else None
    print('%s: p %.9f tau %.9f growth %.7f'%(name,float(p.mid()),tau,up(G))); R={}
    if crit is not None:
        v=solve(1.); print('   V =',v); 
        if v is None: print('   REFUSED: no solution of the tree equation'); return None
        assert solve(1.0005) is not None; a,b=W(v,area=True); f=4*pi*pi*crit; print('   criterion 4 pi^2 b K <= %.6f (l<=20: %.5f exact counts, l<=100: %.6f, tail %.6f)'%(up(f*(a+b)),float((f*sum(x[1]/l*(p*v)**l for l,x in ex.items())).mid()),up(f*a),up(f*b))); return up(f*(a+b))
    return C,W,solve
def vertex(al2,al,l,d,e,P0,C1,tau):
    k=['11','12','13','22','23','33']; args=[al2,al,P0]+[float(l[i]) for i in (1,2,3)]+[float(d[x]) for x in k]+[float(e[x]) for x in k]+[.05]
    o=subprocess.run([bd+'/vertex3']+[float(x).hex() for x in args],capture_output=True,text=True).stdout.strip().split('\n'); worst=9e9; nl=0
    for z in o[:-1]:
        w=z.split(); v=float.fromhex(w[1]); f=list(map(int,w[2:])); ins=[i for i in range(8) for _ in range(max(0,-f[i]))]; outs=[i for i in range(8) for _ in range(max(0,f[i]))]; k0=len(ins)
        F={0:1.}                           # permanent by subsets, positive terms only
        for i in ins:
            H={}
            for m,x in F.items():
                for j,b in enumerate(outs):
                    if not m>>j&1: H[m|1<<j]=H.get(m|1<<j,0.)+x*(1. if i//2==b//2 else tau)
            F=H
        val=v+math.log(F[(1<<k0)-1])
        if k0==1: assert abs(val)<1e-9
        else: nl+=1; worst=min(worst,val)
    n,mo=o[-1].split()[1],float(o[-1].split()[3])
    # one flow >=10: own recursion with t=total of |flows|, flows up to 150, then a quadratic bound
    X=150; em=24*max(0.,max(float(e[x])-(float(l[int(x[0])])+float(l[int(x[1])]))/2 for x in k)); h=lambda r:.5*(al2*r*r-P0*r-lgamma(r+1)); inf=1e9; T=2*X
    ax=[inf]*(T+1); bx=[inf]*(T+1)
    for r in range(X+1):
        for s in range(r,X+1):
            y=h(r)+h(s)-al/2*(r+s)**2; ax[r+s]=min(ax[r+s],y)
            if s>9: bx[r+s]=min(bx[r+s],y)
    D=bx
    for _ in range(3):
        E=[inf]*(len(D)+T)
        for i,x in enumerate(D):
            if x<inf:
                for j,y in enumerate(ax):
                    if x+y<E[i+j]: E[i+j]=x+y
        D=E
    big=min(x+lgamma(t//2+1) for t,x in enumerate(D) if x<inf and t%2==0)-em; dl=al2-2*al; far=.5*(dl*151**2-P0*151)-7*P0*P0/(8*dl)-em
    print('   (V): %s vertices with flows<=9, smallest slack %.3e (%d permanents) and %.3e (others); a flow 10..150: %.3f; beyond: %.0f'%(n,worst,nl,mo,big,far)); return min(worst,mo-1e-9,big,far)>1e-9 and dl>0
def wilson():
    c=json.load(open(cert)); beta=betaover or c['beta']; a=q(c['a']); u=[Fr(x) for x in c['u']]; eta=[Fr(x) for x in c['eta']]; um=max(u); assert sum(eta)==1 and min(eta)>0 and min(u)>0 and 8*Fr(c['a'])*um<1
    X=lambda n:sum((q(h)*(-q(z)*n*n/2).exp() for z,h in zip(u,eta)),arb(0)); ok,low,at=positive(beta,X,lambda n:(-q(min(u))*(2*n+1)/2).exp()); print('beta',beta,'(Q) lower bound %.3e at t=%.4f'%(low,at)); 
    if not ok: print('   REFUSED: (Q) is not proved (or false)'); return False
    lam=2*pi*pi*a*a; B=4*pi*pi*a; al=2*lam*q(um); l=[Fr(0)]+[Fr(x) for x in c['l']]; d={k:Fr(v) for k,v in c['d'].items()}; e={k:Fr(v) for k,v in c['e'].items()}; mp={}
    cl=lambda r:min(abs(r),3); ky=lambda x,y:'%d%d'%tuple(sorted((cl(x),cl(y)))); w=9e9; n=0
    for t in itertools.product(range(-5,6),repeat=4):
        if t[0]<0 or not any(t): continue      # the flip c -> -c changes nothing
        s=sum((t[i]+t[(i+1)%4])**2 for i in range(4)); r=sum(l[cl(x)] for x in t)
        for i in range(4):
            x,y=t[i],t[(i+1)%4]
            if x*y>0: r+=d[ky(x,y)]
            if x*y<0: r-=e[ky(x,y)]
        if s not in mp: mp[s]=dn(-sum((q(h)*(lam*s*q(z-um)).exp() for z,h in zip(u,eta)),arb(0)).log()) if s else 0.
        w=min(w,mp[s]-float(r)); n+=1
    print('   (P): %d plaquettes with entries up to 5 checked one by one, smallest slack %.3e'%(n,w))
    if w<=1e-9: print('   REFUSED: (P) fails'); return False
    C1=al-q(d['11']); tau=up(C1.exp()); P0=B-6*al+6*q(l[1]); p=up((-P0).exp())
    if not vertex(dn(B-6*al),up(al),l,d,e,up(P0),up(C1),tau): print('   REFUSED: (V) fails'); return False
    bb=sum((q(h/z) for z,h in zip(u,eta)),arb(0)); ub=sum((q(h*z) for z,h in zip(u,eta)),arb(0)); y=finish(tau,p,'Wilson',bb)
    if y: print('   kappa >= %.4f'%dn((1-arb(y).sqrt())**2/ub),' E(1/u)=%.6f E(u)=%.6f'%(float(bb.mid()),float(ub.mid())))
    return bool(y) and y<1
def villain(b,per=None):
    X=pi*pi*q(b); z={k:Fr(0) for k in ('11','12','13','22','23','33')}; tau=up((X/48).exp()); p=up((-X/6).exp()); assert vertex(dn(X/6),up(X/48),[Fr(0)]*4,z,z,up(X/6),up(X/48),tau)
    if per is None:
        y=finish(tau,p,'Villain b='+b,q(b)); print('   kappa >= %.4f'%dn(q(b)*(1-arb(y)))) if y else None; return bool(y) and y<1
    ok,low,at=positive(per,lambda n:(-arb(n*n)/(2*q(b))).exp(),lambda n:(-(arb(2*n+1))/(2*q(b))).exp()); print('beta',per,'b',b,'(Q) lower bound %.3e at t=%.4f'%(low,at)); assert ok
    C,W,solve=finish(tau,p,'loops b='+b,None); best=None
    for i in range(2,100,2 if b!='1.41' else 1):
        a=i/1000; v=solve(up(arb(a).exp()))
        if v is None: break
        if v>1+a: continue
        y=arb(up(arb(a).exp()))*v; w=[sum(W(y,k),arb(0)) for k in range(5)]     # theta=d/dlog s: with g=1/(1-w1/V), D=g d/dy, V=1+w0(y)
        V=1+w[0]; f0,f1,f2=w[1],w[2],w[3]; Q0=1-w[1]/V; Q1=-(w[2]/V-w[1]**2/V**2); Q2=-(w[3]/V-3*w[1]*w[2]/V**2+2*w[1]**3/V**3)
        if dn(Q0)<=0: continue
        h=f0/Q0; h1=f1/Q0-f0*Q1/Q0**2; h2=f2/Q0-2*f1*Q1/Q0**2-f0*Q2/Q0**2+2*f0*Q1**2/Q0**3; D2=h1/Q0; D3=(h2/Q0-h1*Q1/Q0**2)/Q0
        K=arb(3)/2048*D3; c=up(arb('0.2527310101')*(1/(2*q(b))+2*pi*pi*K))
        if best is None or c<best[0]: best=(c,a,v-1)
    print('   perimeter: a=%.3f V(e^a)-1<=%.6f  c<=%.4f (third derivative of V in closed form; spin wave part %.5f)'%(best[1],best[2],best[0],.2527310101/(2*float(Fr(b))))) if best else print('   REFUSED: no a with V(e^a)<=1+a')
    return best is not None
if __name__=='__main__':
    good=wilson()
    if good and not betaover: good=villain('1.39') and villain('1.41','5.56') and villain('1.5','6') and not villain('1.3')
    print('RESULT program 3: '+('ACCEPTED' if good else 'REFUSED')); sys.exit(0 if good else 1)

#!/usr/bin/env python3
"""Second program for the theorem at fixed hopping: every inequality of Sections 4 to 6 in ball arithmetic (python-flint, arb)
and exact fractions. Shares no code with chain_a.py. usage: chain_b.py proof | tables"""
import sys, itertools
from fractions import Fraction as Q
from math import comb
from flint import arb, ctx
ctx.prec=200
def A(x): return arb(x.numerator)/arb(x.denominator) if isinstance(x,Q) else arb(x)
def up(x): return arb(x.mid()+x.rad()) if not isinstance(x,Q) else A(x)
def lo(x): return arb(x.mid()-x.rad())
def le(x,y): return bool(A(x)<=A(y))           # certified
def amax(x,y): return up(x) if le(y,x) else (up(y) if le(x,y) else arb.max(up(x),up(y)))
# ---- 1. norms of one bond, t=1, U=0 (the worst case: k grows with U, its eigenvectors stay). Exact elimination n^2-X*X>=0
def bond():
    N=256
    def hopto(x):                                # sum_i c+_i c'+_i + h.c. in occupation states: modes i and 4+i
        r=[]
        for i in range(4):
            a,b=1<<i,1<<(4+i)
            if not x&a and not x&b: y=x|b; s=(-1)**bin(x&(b-1)).count('1'); s*=(-1)**bin(y&(a-1)).count('1'); r.append((y|a,s))
            if x&a and x&b: y=x^a; s=(-1)**bin(x&(a-1)).count('1'); s*=(-1)**bin(y&(b-1)).count('1'); r.append((y^b,s))
        # second line is the adjoint of the first
        return r
    T=[dict() for _ in range(N)]
    for x in range(N):
        for y,s in hopto(x):
            if y>x: T[x][y]=Q(s); T[y][x]=Q(s)   # creation part defines the matrix, annihilation is its transpose
    # one rung: bits 1u,1d,2u,2d; singlet (|1u2d>-|1d2u>)/sqrt2 up to the order of creators
    sa,sb=0b1001,0b0110
    def PR(r):                                   # projection on {empty, singlet} as sparse dict
        if r==0: return {0:Q(1)}
        if r==sa: return {sa:Q(1,2),sb:SG*Q(1,2)}
        if r==sb: return {sb:Q(1,2),sa:SG*Q(1,2)}
        return {}
    return N,T,PR
# singlet in occupation states c+_k1 c+_k2|0> with k1<k2: c1u+ c2d+ and c1d+ c2u+; S1.S2 is minimal on the DIFFERENCE
SG=-1
sa,sb=0b1001,0b0110
N,T,PR=bond()
def odd(r): return bin(r).count('1')&1
def mul(X,Y):                                    # X*Y, matrices as list of column dicts
    R=[dict() for _ in range(N)]
    for j in range(N):
        for k,v in Y[j].items():
            for i,w in X[k].items():
                z=R[j].get(i,0)+w*v
                if z: R[j][i]=z
                else: R[j].pop(i,None)
    return R
def tr(X):
    R=[dict() for _ in range(N)]
    for j in range(N):
        for i,v in X[j].items(): R[i][j]=v
    return R
def add(X,Y,c=1):
    R=[dict(d) for d in X]
    for j in range(N):
        for i,v in Y[j].items():
            z=R[j].get(i,0)+c*v
            if z: R[j][i]=z
            else: R[j].pop(i,None)
    return R
Id=[{j:Q(1)} for j in range(N)]
def onR(f): return [{i|(j&0xf0):v for i,v in f(j&15).items()} for j in range(N)]
def onS(f): return [{(i<<4)|(j&15):v for i,v in f(j>>4).items()} for j in range(N)]
P1,P2=onR(PR),onS(PR); PP=mul(P1,P2); Oa=[{j:Q(1)} if odd(j&15) else {} for j in range(N)]; Ob=[{j:Q(1)} if odd(j>>4) else {} for j in range(N)]
G1=add(add(Id,P1,-1),Oa,-1); QQ=add(Id,PP,-1)
def below(X,n):                                  # |X| <= n ?  LDL of n^2-X*X, blockwise
    S=mul(tr(X),X); n2=n*n; seen=set()
    for a in range(N):
        if a in seen: continue
        st=[a]; comp=[]; seen.add(a)
        while st:
            x=st.pop(); comp.append(x)
            for y in S[x]:
                if y not in seen: seen.add(y); st.append(y)
        m=len(comp); M=[[-S[comp[j]].get(comp[i],Q(0))+(n2 if i==j else 0) for j in range(m)] for i in range(m)]
        for k in range(m):
            p=M[k][k]
            if p<0 or (p==0 and any(M[i][k] for i in range(k,m))): return False
            if p==0: continue
            for i in range(k+1,m):
                if M[i][k]:
                    f=M[i][k]/p
                    for j in range(k,m): M[i][j]-=f*M[k][j]
    return True
def kinv(u):                                     # (k_R+k_R')^-1 after one hop: 1 electron: 1, 3 electrons: 2u+3
    e={1:Q(1),3:2*u+3}; return [{j:1/(e[bin(j&15).count('1')]+e[bin(j>>4).count('1')])} if odd(j&15) and odd(j>>4) else {} for j in range(N)]
Ab=mul(mul(T,P1),P2); Ki=kinv(Q(0)); Y=mul(Ki,Ab); h=mul(tr(Ab),Y); R=mul(mul(QQ,T),QQ); Mv=mul(mul(Ob,T),Oa); Mv=mul(add(Id,Oa,-1),Mv); Mv=mul(Mv,add(Id,Ob,-1))
norms={'al':(Ab,Q('2.2883')),'y':(Y,Q('1.1206')),'h':(h,Q('2.5354')),'r':(R,Q('3.5193')),'m':(Mv,Q('3.0001')),'TP':(mul(T,P1),Q('2.2883')),'GTO':(mul(mul(G1,T),Oa),Q('3.5193')),'T':(T,Q(4))}
# ---- 2. second order of the bond, exact, staggered and uniform rungs
def second(u):
    Yu=mul(kinv(u),Ab); hh=mul(tr(Ab),Yu); e=lambda a,b: sum(x*y*hh[j].get(i,0) for i,x in a.items() for j,y in b.items())
    s1={sa:Q(1),sb:SG*Q(1)}; z={0:Q(1)}
    def pr(a,b): return {i|(j<<4):v*w for i,v in a.items() for j,w in b.items()}
    p00,pss,p0s=pr(z,z),pr(s1,s1),pr(z,s1)
    f00=e(p00,p00); fss=e(pss,pss)/4; f0s=e(p0s,p0s)/2; off=e(pss,p00)/2
    return f00,fss,f0s,off
def uniform(u):                                  # the same bond with equal rungs: electrons hop, c+c'+h.c.
    X=[dict() for _ in range(N)]
    for x in range(N):
        for i in range(4):
            a,b=1<<i,1<<(4+i)
            for p,q_ in ((a,b),(b,a)):
                if x&q_ and not x&p: y=x^q_; s=(-1)**bin(x&(q_-1)).count('1')*(-1)**bin(y&(p-1)).count('1'); X[x][y|p]=Q(s)
    Xp=mul(mul(X,P1),P2); hh=mul(tr(Xp),mul(kinv(u),Xp)); z={0:Q(1)}; s1={sa:Q(1),sb:SG*Q(1)}
    pr=lambda a,b:{i|(j<<4):v*w for i,v in a.items() for j,w in b.items()}; e=lambda a,b: sum(x*y*hh[j].get(i,0) for i,x in a.items() for j,y in b.items())
    s0,ss,zs,zz=pr(s1,z),pr(s1,s1),pr(z,s1),pr(z,z); return e(zz,zz),e(ss,ss)/4,e(s0,s0)/2,e(s0,zs)/2
# ---- 3. the polynomial v, exact Bernstein subdivision
V=[Q(x) for x in ('0.3505','1.0030','0.1011','-0.5933','0.9939','-0.2088','-0.7541','0.4746','-0.0156')]
def nonneg(p,a,b,depth=0):
    n=len(p)-1; w=b-a; q=[Q(0)]*(n+1)            # p(a+w s)
    for k,c in enumerate(p):
        for j in range(k+1): q[j]+=c*comb(k,j)*a**(k-j)*w**j
    B=[sum(Q(comb(i,j),comb(n,j))*q[j] for j in range(i+1)) for i in range(n+1)]
    if min(B)>=0: return True
    if min(B[0],B[-1])<0 or depth>40: return False
    m=(a+b)/2; return nonneg(p,a,m,depth+1) and nonneg(p,m,b,depth+1)
# ---- 4. E[v g], E[v gamma g], g=((1-x)(1+.97x))^(-1/2), x=mean of three cosines
def lattice(nmax=1000):
    s0,s1=1,3; p=[arb(1)]; c2=1                  # p[n]: return probability after 2n steps
    for n in range(1,nmax+1):
        c2=c2*2*(2*n-1)//n; p.append(arb(c2*s1)/arb(36)**n); s0,s1=s1,((10*n*n+10*n+3)*s1-9*n*n*s0)//((n+1)**2)
    w=arb(6).sqrt()/(32*arb.pi()**3)*A(Q(1,24)).gamma()*A(Q(5,24)).gamma()*A(Q(7,24)).gamma()*A(Q(11,24)).gamma()
    tail=w-sum(p); g=[arb(1),A(Q(3,200))]
    for n in range(1,2*nmax+1): g.append((A(Q(3,100)*n+Q(3,200))*g[n]+A(Q(97,100)*n)*g[n-1])/(n+1))
    gm=max(float(abs(g[-1]).upper()),float(abs(g[-2]).upper()),float(abs(g[-9]).upper()),float(abs(g[-10]).upper()))*1.0001
    out=[]
    for sh in (0,1):
        tot=arb(0)
        for n in range(nmax+1):
            tot+=p[n]*sum(A(V[k])*g[2*n-k-sh] for k in range(9) if 2*n-k-sh>=0)
        out.append(tot+arb(0,float(sum(map(abs,V)))*1.0001*gm*float(tail.upper())))
    return out,w
# ---- 5. trial energy of the magnet at D=5/6: product over cubes of eight spins with a common direction, exact
def trial(D=Q(5,6)):
    import numpy as np
    ed=[(i,i^(1<<k)) for i in range(8) for k in range(3) if i<i^(1<<k)]; H=np.zeros((256,256)); M=np.zeros((256,256))
    HQ=[dict() for _ in range(256)]
    for x in range(256):
        d=Q(0)
        for i,j in ed:
            a,b=(x>>i)&1,(x>>j)&1; d-=D*Q(1,4)*(1 if a==b else -1)
            if a!=b: HQ[x][x^(1<<i)^(1<<j)]=Q(1,2)
        HQ[x][x]=d
        for i in range(8): M[x^(1<<i),x]=.5
    for x in range(256):
        for y,v in HQ[x].items(): H[y,x]=float(v)
    psi=np.ones(256)/16
    for _ in range(60):
        mm=psi@M@psi/8; w,z=np.linalg.eigh(H+3*mm*M); psi=z[:,-1]*np.sign(z[:,-1].sum())
    q=[int(round(x*10**6)) for x in psi]; nn=sum(a*a for a in q)
    e=sum(q[y]*v*q[x] for x in range(256) for y,v in HQ[x].items()); m=Q(sum(q[x^(1<<i)]*q[x] for x in range(256) for i in range(8)),2*8*nn)
    return (Q(e)/nn+12*m*m)/8
def magnet(D0,D1,est,I,c0):                      # Theorem 2: the magnet itself, no electrons, D in [D0,D1]
    D=A((D0+D1)/2)+arb(0,float((D1-D0)/2)*1.0000001); c=A(c0); den=2*(24*c).sqrt(); i0,i1=I; q4=arb(1)/4
    f=lambda r: A(Q(7,80))+r-(6*r*(1+D)*(i0+i1))/den-c.sqrt()*(i0+A(Q(97,100))*i1)/(2*arb(24).sqrt())
    r=lo(A(est)/3/(2+D)); return 2*min(float(f(r).lower()),float(f(q4).lower()))/float(A(sum(V)).upper())
# ---- 6. the chain
def chain(tJ,u0,u1,win,c0,I,est,x=Q(4,5),scale=None,need=True):
    """order parameter from below for U/J_b in [u0,u1], t/J=tJ, window win (units K). scale: factors on error terms"""
    S=lambda k: arb(1) if not scale else A(Q(scale.get(k,1)))
    t=A(Q(8,3)*tJ); J=2*t*t; u=A((u0+u1)/2)+arb(0,float((u1-u0)/2)*1.0000001); ell=3
    v=1/(2*u+3); B=(3-v)/2; a=((5+v)/2+2/(u+2))/2
    Dl,Du=[(5+1/(2*z+3)-4/(z+2))/4 for z in (u0,u1)]; D=A((Dl+Du)/2)+arb(0,float((Du-Dl)/2)*1.0000001); oneD=up(1/(1-A(Du)))
    al,y,eta,r,m=[A(Q(z)) for z in ('2.2883','1.1206','1.2677','3.5193','3.0001')]; w=A(win)
    s6=arb(6).sqrt(); cP=s6*al; cG=s6*r; tau=4*s6*t; f=up(3*B*t*t/2+w*J/2)
    dA=S('L7')*(3*eta*((1+y*y*t*t)**72-1)+18*f*y*y*t*t/J)
    def loc(p):
        q=p.sqrt(); g=S('L4')*cG*t*q/2; q2=S('L4')*(cP*t*q+tau*g); q1=(al*t+4*arb(2).sqrt()*t*g)/2+q2; return q,g,q1,q2
    def g01(x):
        e=S('e')*(6*m*t)**2/A(x); g0=1/(A(x)-e); return g0,1/(A(x)-e-6*m*t)-g0
    def Err(x,p):
        q,g,q1,q2=loc(p); g0,g1=g01(x); return S('L6')*(3*eta*(10*(g0+g1)+46*g1)*p+24*arb(2).sqrt()*t*q1*g/J)+(3*B/4)*g0*p+3*f/J*p
    p=arb(1); g0,g1=g01(x)
    for _ in range(200):
        k=up(((g0-1)*(1+3*a/4+3*B/4)+dA+Err(x,p)+w)/(1-A(x))*J); p=k if le(k,p) else p
    q,g,q1,q2=map(up,loc(p)); G0,G1=g01(Q(1)); err=up(dA+(G0-1)*(3*a+3*B)/4+Err(Q(1),p)+w)
    Alow=lo((A(est)-err)/(3*G0)); zeta=up((err+G0-1)/(3*G0))*oneD
    n=arb(1)/2+3*y*t; r2=arb(2).sqrt(); r3=arb(3).sqrt()
    parts={'bb (b != b\') with O':540*al*y*t*t*p,'field at broken rungs':9*p*J/8,'window':w*J/2,'D with [O,h]':132*y*t*q1*eta*J,'D with [F,O]':12*y*t*q1*f,'D with B':132*al*y*y*t**3*q1,
     'D with bb':1920*r3*al*y*y*t**3*q,'moves':6*m*t*p,'R, G part':A(Q(43,10))*r*t*q1*g,'O,R,D':768*r*y*t*t*(q2+r2*g),'D,R,D':4224*y*y*r*t**3*q,'O,F,D':72*q*f*y*t,'D,F,D':396*f*y*y*t*t}
    dC=up(sum(S(k)*z for k,z in parts.items())/J)
    i0=1-(-arb(ell)).exp(); kap=4*(1-(-arb(2*ell)).exp()); z=up(arb.max(3*y*t,q/2+y*t/2+6*y*t*q))
    hh=6*eta*J+f+33*y*r*t*t*(1+r2*q)+6*r2*r*t*q+6*al*y*t*t*q1+60*r3*al*y*t*t*q+18*y*t*f
    eb=S('L9')*up(r2/kap*(2*hh*(ell-1+(-arb(ell)).exp())+i0*(4*q*z+4*n*g)+4*n*tau*q+2*z*tau+2*n*tau*q+2*n*f+2*n*tau*tau+(arb(1)/2+6*y*t)*g/r2)+3*y*t*q1)
    v1=A(sum(V)); vn=A(sum(map(abs,V))); c=A(c0); den=2*(6*kap*c).sqrt(); i00,i11=I
    aterm=(3/kap).sqrt()*c.sqrt()*r2/(2*kap)*2*vn*128*ell*i0*i0*t*t
    def rhs(r1,r3_): return A(Q(7,80))*(1-p)+r1-(6*(r1+D*r3_)*i00+6*(D*r1+r3_)*i11+dC*i00)/den-c.sqrt()*(i00+A(Q(97,100))*i11)/(2*(6*kap).sqrt())-(vn+v1)*eb-aterm
    q4=arb(1)/4; lowr=(Alow-A(Du)*zeta)/(2+A(Du)) if le(A(Du)*zeta,Alow) else arb(0); lowr=lo(lowr)
    # the coefficient of r3 is negative: r3 as large as allowed
    assert le(D*i00+i11,1000) and le(0,D*i00+i11)
    vals=[rhs(lowr,arb.min(lowr+zeta,q4)),rhs(q4,q4)]+([rhs(q4-zeta,q4)] if le(lowr,q4-zeta) else [])
    m1=min(float(z.lower()) for z in vals)/float(v1.upper())
    if m1<=0: P=-1.0
    else:
        aa=2*arb(m1)-g                          # cross term of the last step
        P=float(((aa.sqrt()-q)**2).lower()) if le(q*q,aa) and le(0,aa) else -1.0
    info=dict(m1=m1,p=float(p.upper()),q=float(q.upper()),g=float(g.upper()),err=float(err.upper()),zeta=float(zeta.upper()),dC=float(dC.upper()),eb=float(eb.upper()),parts={k:float((z/J).upper()) for k,z in parts.items()})
    return P,info
CASES=[('1',Q(0),Q(1,1600),Q(1,1000),1,'0.005',0),('2',Q(1,3),Q(1,2000),Q(1,1000),12,'0.004',0),('3',Q(2,3),Q(1,2500),Q(1,1000),40,'0.013',0),('4',Q(1),Q(1,3000),Q(1,1000),90,'0.013',0),('5',Q(1),Q(1,10000),Q(1,1000),40,'0.034',0),('6',Q(2,3),Q(1,10000),Q(5,1000),40,'0.022',0),('7',Q(0),Q(1,3000),Q(15,1000),1,'0.015',0),('8',Q(0),Q(1,10000),Q(25,1000),1,'0.015',0)]
if __name__=='__main__':
    import numpy as np, resource
    ok=True
    def say(name,b):
        global ok; ok&=bool(b); print(('ok   ' if b else 'FAIL ')+name)
    for k,(X,n) in norms.items(): say('norm %s <= %s, and not <= %s'%(k,float(n),float(n)-.002),below(X,n) and not below(X,n-Q(1,500)))
    for u in (Q(0),Q(1,3),Q(2,3),Q(1),Q(7,5),Q(3,2)):
        a,b,c,o=second(u); Ds=(a+b-2*c)/2; v=1/(2*u+3)
        say('second order, staggered, u=%s: D=%s, |off|=1'%(u,Ds),abs(o)==1 and Ds==1+(u*u-2)/(2*(2*u+3)*(u+2)) and a-b==(3-v)/2 and (Ds<1)==(u*u<2))
    for u in (Q(-1,2),Q(0),Q(1,2),Q(4,3),Q(20)):
        a,b,c,o=uniform(u); Du=(2*c-a-b)/2; say('second order, uniform, U=%s J: D=%s'%(u*Q(3,4),Du),o==1 and Du==1-1/(2*(u+2)) and Du==1-3/(8*u*Q(3,4)+12))
    lin=V[:]; lin[0]-=Q(35,100); lin[1]-=1
    say('v >= max(0,.35+x) on [-1,1]',nonneg(V,Q(-1),Q(-7,20)) and nonneg(lin,Q(-7,20),Q(1)))
    est=trial(); say('trial energy at D=5/6: %.6f >= .8132'%float(est),est>=Q('0.8132')); est=Q('0.8132')
    I,W=lattice(); print('     Watson',W.str(12),' E[vg]',I[0].str(8),' E[v x g]',I[1].str(8))
    def run(um,tJ,win,n,**kw):
        worst=None
        for i in range(n):
            a,b=um*i/n,um*(i+1)/n
            best=max((chain(tJ,a,b,win,c0,I,est,**kw) for c0 in ((Q(13,10),Q(3,2)) if n>1 else (Q(1),Q(12,10),Q(13,10),Q(14,10),Q(3,2),Q(17,10)))),key=lambda z:z[0])
            if worst is None or best[0]<worst[0]: worst=best
        return worst
    if len(sys.argv)<2 or sys.argv[1]=='proof':
        for nm,um,tJ,win,n,cl,_ in CASES:
            P,inf=run(um,tJ,win,n); say('case %s: U <= %s J, t <= J/%s, window %s K: P >= %.5f (claimed %s)'%(nm,um*Q(3,4),1/tJ,win,P,cl),P>=float(cl))
            if nm in '12': print('     ',{k:('%.2e'%z) for k,z in inf.items() if k!='parts'})
        w=1.
        for i in range(10):
            a,b=Q(1,2)+Q(i,20),Q(1,2)+Q(i+1,20); w=min(w,max(magnet(a,b,trial(a),I,c0) for c0 in (Q(1),Q(12,10),Q(14,10))))
        say('Theorem 2: P >= %.4f (claimed 0.045) for 1/2 <= D <= 1'%w,w>=.045)
        print('controls, each must be refused')
        say('t = J/1200 refused',run(Q(0),Q(1,1200),Q(1,1000),1)[0]<0); say('window .3 K refused',run(Q(0),Q(1,1600),Q(3,10),1)[0]<0)
        say('bare pair operator (+.87 J\' in the commutator) refused',run(Q(0),Q(1,1600),Q(1,1000),1,scale={'window':Q(1741)})[0]<0)
    else:
        P,inf=run(Q(0),Q(1,1600),Q(1,1000),1); print('parts of dC (units J\'):',{k:'%.1e'%z for k,z in inf['parts'].items()})
        keys=['L4','e','L6','L7','L9']+list(inf['parts'])
        for nm,um,tJ,n in (('a',Q(0),Q(1,1600),1),('c2 at U=3J/4',Q(1),Q(1,3000),0)):
            out=[]
            for k in keys+['ALL']:
                a,b=Q(1),Q(4000)
                for _ in range(14):
                    mid=(a+b)/2 if b-a<8 else Q(int((float(a)*float(b))**.5*1000),1000)
                    sc={z:mid for z in keys} if k=='ALL' else {k:mid}
                    P=max(chain(tJ,um,um,Q(1,1000),c0,I,est,scale=sc)[0] for c0 in (Q(13,10),Q(3,2)))
                    if P>0: a=mid
                    else: b=mid
                out.append('%s %.3g'%(k,float(a)))
            print('factor on one error term at which the order is lost, case',nm,':',', '.join(out))
        for um in (Q(0),Q(2,3),Q(1)):
            row=[]
            for d in (1600,2000,3000,5000,10000,10**6):
                a,b=Q(0),Q(1,2)
                for _ in range(12):
                    mid=(a+b)/2; P=max(chain(Q(1,d),um,um,mid,c0,I,est)[0] for c0 in (Q(13,10),Q(3,2)))
                    if P>0: a=mid
                    else: b=mid
                row.append('J/%d %.4f'%(d,float(a)))
            print('largest window (units K) with order, U=%s J:'%(um*Q(3,4)),', '.join(row))
    print('ALL OK' if ok else 'NOT OK','peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

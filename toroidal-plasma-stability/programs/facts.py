# RIGOROUS enclosures (python-flint) of shape, beta, safety factor, current. Usage: facts.py exA.json | exB.json | exC.json
import math, sys, json, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import cert1; cert1.load(sys.argv[1]); al,k2,dd,P,A,psib=cert1.al,cert1.k2,cert1.d,cert1.P,cert1.A,cert1.psib; M=A+P
from flint import arb, ctx, fmpq
ctx.prec=100
q=lambda a,b=1:arb(fmpq(a,b))
def L(r): r=arb(r) if not isinstance(r,arb) else r; return r.log()/(r-1)
def U(r): r=arb(r); return arb(k2/4)*(r-1)**2+arb(dd)*(r*r.log()-r+1)
FK,FD=float(k2.p)/float(k2.q),float(dd.p)/float(dd.q)
def fl(x): return fmpq(int(round(x*2**44)),2**44)
def root(target,side):   # certified enclosure of the solution of U=target (target arb) on the side of 1
    t=float(target.mid()); lo,hi=(1.0,2.5) if side>0 else (.05,1.0)
    for _ in range(60):
        m=(lo+hi)/2; u=FK/4*(m-1)**2+FD*(m*math.log(m)-m+1)
        if (u<t)==(side>0): lo=m
        else: hi=m
    e=fmpq(1,2**30); a,b=fl(lo)-e,fl(lo)+e; ua,ub=U(a),U(b)
    if side>0: assert ua<target and ub>target
    else: assert ua>target and ub<target
    return a,b
def w2(r): return arb(al)*arb(r)+arb(1-al)
quarter=arb(psib); rm,rp=root(quarter,-1),root(quarter,1); Rmin,Rmax=arb(rm[0]).union(arb(rm[1])).sqrt(),arb(rp[0]).union(arb(rp[1])).sqrt()
a=(Rmax-Rmin)/2; Rg=(Rmax+Rmin)/2
N=40000; lo,hi=rm[0],rp[1]; num=arb(0); den=arb(0); top=arb(0); I=arb(0); pts=[lo+(hi-lo)*i/N for i in range(N+1)]; Us=[U(p) for p in pts]; dr=arb((hi-lo)/N); zl=0.0
for i in range(N):
    x,y=pts[i],pts[i+1]
    um=arb(0) if x<=1<=y else (Us[i+1] if y<1 else Us[i]); uM=arb(max(Us[i],Us[i+1],key=lambda t:float(t.mid())))
    gl,gu=quarter-uM,quarter-um
    if gu<0: continue
    sl=gl.sqrt() if gl>0 else arb(0); su=gu.sqrt() if gu>0 else (abs(gu).upper()).sqrt(); gs=sl.union(su); gg=(gl if gl>0 else arb(0)).union(gu)
    W=w2(x).union(w2(y)); s=gs/W.sqrt(); den+=s*dr; num+=gg*s*dr; zu=(su/W.sqrt()).upper(); top=zu if zu>top else top; I+=2*s*(arb(P)+arb(A)/arb(x).union(arb(y)))/2*dr
    if quarter-Us[i]>0: zl=max(zl,float(((quarter-Us[i])/w2(x)).sqrt().lower()))
Zm=arb(zl).union(top)
print('R_min',Rmin.str(6),'R_max',Rmax.str(6),'R_g/a',(Rg/a).str(6),'Z_max',Zm.str(5),'elongation Z_max/a',(Zm/a).str(5))
avg=q(2,3)*num/den                    # volume average of psib-psi
def qs(psi,F0sq,n=6000):              # q=(F/(8 pi)) int_0^{2pi} rho'(v)/(rho w) dt, v=sqrt(psi) cos t, rho'(v)=2 sqrt(U2)/(k2/2+d L), U2=k2/4+d(rL-1)/(r-1)
    s=arb(psi).sqrt(); F=(arb(F0sq)-arb(2*A)*arb(psi)).sqrt(); h=arb.pi()/n; rs=[]
    for i in range(n+1):
        v=s*(h*i).cos(); 
        if 2*i==n: rs.append((fmpq(1),fmpq(1))); continue
        rs.append(root(v*v,1 if 2*i<n else -1))
    def LM(r):
        if r==1: return arb(1),q(1,2)
        l=L(r); return l,(arb(r)*l-1)/(arb(r)-1)
    tot=arb(0)
    for i in range(n):
        b,a_=rs[i][1],rs[i+1][0]; (l1,m1),(l2,m2)=LM(a_),LM(b)     # L and M=(rL-1)/(r-1) are decreasing
        l=l1.union(l2); M=m1.union(m2); r=arb(a_).union(arb(b)); tot+=2*(arb(k2/4)+arb(dd)*M).sqrt()/(arb(k2/2)+arb(dd)*l)/(r*w2(a_).union(w2(b)).sqrt())*h
    return F/(8*arb.pi())*2*tot
for F2 in ((fmpq(45,2),fmpq(25)) if cert1.name=='A' else (1/cert1.UMAX,)):
    be=2*arb(P)*avg/arb(F2); B0=arb(F2).sqrt()/Rg; mt=q(4,10)*arb.pi()     # mu0 in units T m/MA
    print('F0^2',F2,'q0',(arb(F2)/arb(2*M-4)).sqrt().str(6),'| q95',qs(psib*fmpq(95,100),F2).str(5),'q_edge',qs(psib,F2).str(5),'q(half)',qs(psib/2,F2,3000).str(4),'| beta(field F0/R_g, F0=R B_phi on the axis)',(be*Rg*Rg).str(4),'beta(vacuum field F(psib)/R_g)',(be*Rg*Rg*arb(F2)/(arb(F2)-arb(2*A*psib))).str(4),'beta(field at the axis R=1)',be.str(4),'on axis 2p/B^2',(2*arb(P*psib)/arb(F2)).str(6),'| eta>',(1-arb(2*M*cert1.ZB)/arb.pi()/arb(F2).sqrt()).str(5),'| normalised beta %·m·T/MA',(100*be*Rg*Rg*a*B0/(I/mt)).str(4))
print('RESULT facts OK example',cert1.name)

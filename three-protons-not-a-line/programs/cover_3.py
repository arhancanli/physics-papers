"""Covering, program 3 (an additional check of the inequality and of the holes; it takes the levels from the list and does not read the records).  Fractions, only the table of G in doubles with a reserve; written from the formulas of Section 5 of the paper, not from cover_1.py or cover_2.py.
usage: cover_3.py LIST.json
For a rectangle [a-,a+]x[b-,b+] with node (p,q)=(ia/64,ib/64), level z and (t,f,g):
 v = -R(2t-t^2)+|t^2-t|(2 s1 R+s2 rR)+t^2 LT+t (s1^2/(1-s1)^3 (rR+(rR+2R+U)/24)+al^2/(p t)+be^2/(q t)+ga^2/((p+q)t)) must be <0 (<=0) and <z, for every (a,b) of it."""
import sys, json, bisect
from fractions import Fraction as F
R=F(13433,10000); rR=F(115901,100000); assert rR*rR>=R
MU=F(2875,10000); C2=[F(29,5),F(12,5),F(17,10),F(3,2)]                       # |w''| on the quarters
def prof():
    """w and w' at multiples of 1/128 by exact integration of w''; checks w(1)=1, w'(1)=0, int w=1-MU"""
    h=F(1,128); w=[F(0)]; d=[F(57,20)]; I=F(0)
    for j in range(128):
        c=C2[j//32]; I+=w[-1]*h+d[-1]*h*h/2-c*h**3/6; w.append(w[-1]+d[-1]*h-c*h*h/2); d.append(d[-1]-c*h)
    assert w[-1]==1 and d[-1]==0 and I==1-MU; return w,d
WW,WD=prof()
EG=[F(0),F(1,500)]                                                             # grid for e, ratio about 1.01
while EG[-1]<F(9,10): EG.append(F(int(EG[-1]*101*10000)+1,1000000))
def gtab(sg):
    """T[k] >= sup over 0<=e'<=EG[k], x in [0,1] of (1/4)|w''| e'|(1+sg e'w)^-3-1| - (5/8) e'^2 w'^2 (1+sg e'w)^-4"""
    T=[F(0)]; X=[float(x) for x in WW]; Y=[float(x) for x in WD]
    for k in range(1,len(EG)):
        lo,hi=float(EG[k-1]),float(EG[k]); m=0.
        for j in range(128):                                                   # doubles, relative slack 1e-9 per value: far above rounding
            c=float(C2[j//32]); A=.25*c*hi*abs((1+sg*hi*X[j+1])**-3-1); B=.625*lo*lo*Y[j+1]**2*((1+lo*X[j+1])**-4 if sg>0 else (1-lo*X[j])**-4); m=max(m,A*(1+1e-9)-B*(1-1e-9)+1e-12)
        T.append(max(T[-1],F(int(m*10**12)+1,10**12)))
    return T
GP,GM=gtab(1),gtab(-1)
def G(sg,e):
    if e<=0: return F(0)
    k=bisect.bisect_left(EG,e); return (GP if sg>0 else GM)[k]
def kk(sg,e): return e*e*(3+2*sg*e)/(1+sg*e)**2
def up(x): return F(-((-x.numerator*10**9)//x.denominator),10**9)              # round up to 1e-9 (sizes of the fractions)
def side(c,l,h,f):
    """a0 in [l,h], displaced to c=t p: returns upper bounds of e, k, e/(f a0), G/(f a0)^2 and al^2"""
    am,an=c/l-1,c/h-1; q=1-MU*f; e=k=r=gg=F(0)                                  # am>=an
    if am>0: o=up(am/q); e=max(e,o); r=max(r,o/(f*l)); 
    if an<0: i=up(-an/q); e=max(e,i); r=max(r,i/(f*(l if am>0 else l)))
    if e>=F(9,10): return None
    if am>0: k=max(k,kk(1,o)); gg=max(gg,G(1,o)/(f*l)**2)
    if an<0: k=max(k,kk(-1,i)); gg=max(gg,G(-1,i)/(f*l)**2)
    return e,k,r,gg,max(am*am,an*an)
def v(p,q,t,f,g,a,A,b,B):
    x,y=side(t*p,a,A,f),side(t*q,b,B,g)
    if x is None or y is None: return None
    s1=max(x[0],y[0]); s2=F(57,20)*max(x[2],y[2]); LT=R*max(x[1],y[1])+2*max(x[3],y[3]); U=1/a+1/b+1/(a+b); c=t*(p+q); ga=max((c/(a+b)-1)**2,(c/(A+B)-1)**2)
    return -R*(2*t-t*t)+abs(t*t-t)*(2*s1*R+s2*rR)+t*t*LT+t*(s1*s1/(1-s1)**3*(rR+(rR+2*R+U)/24))+x[4]/p+y[4]/q+ga/(p+q)
def rect(p,q,z,t,f,g,a,A,b,B,dep=0):
    """largest surplus certified: returns smallest z-v over the pieces, None if not certified"""
    assert 0<t<2 and 0<f<=1 and 0<g<=1; w=v(p,q,t,f,g,a,A,b,B); m=None if w is None else min(z,F(0))-w
    if m is not None and m>F(1,20000): return m,1
    if dep==5: return m,1
    M,N=(a+A)/2,(b+B)/2; s=F(9); n=0
    for (c,d) in ((a,M),(M,A)):
        for (e,h) in ((b,N),(N,B)):
            r,k=rect(p,q,z,t,f,g,c,d,e,h,dep+1); n+=k
            if r is None or r<=0: return r,n
            s=min(s,r)
    return s,n
def cover(rs,a0,a1,b1):
    """exact sweep: in every strip between consecutive a-values the b-intervals must cover [strip start, b1]; gaps returned"""
    xs=sorted({F(a0),F(a1)}|{x for r in rs for x in r[:2] if a0<x<a1}); bad=[]
    for l,h in zip(xs,xs[1:]):
        iv=sorted((r[2],r[3]) for r in rs if r[0]<=l and r[1]>=h); top=l
        for c,d in iv:
            if c>top: break
            top=max(top,d)
        if top<b1: bad.append((float(l),float(h),float(top)))
    return bad
def run(nodes,rects,verbose=True):
    rs=[tuple(map(F,r[:4])) for r in rects]; bad=[]; mn=F(9); np=0; used=set(); w=None
    for r,q in zip(rs,rects):
        i=q[4]; ia,ib,_,z=nodes[i]; used.add(i); s,n=rect(F(ia,64),F(ib,64),F(str(z)),F(q[6]),F(q[7]),F(q[8]),*r); np+=n
        if s is None or s<=0: bad.append((q,None if s is None else float(s)))
        elif s<mn: mn,w=s,q
    return bad,mn,w,np,used,cover(rs,F(1,8),F(19),F(19))
if __name__=="__main__":
    d=json.load(open(sys.argv[1])); N,L=d["nodes"],d["rects"]; bad,mn,w,np,used,gap=run(N,L); gap+=cover([tuple(map(F,r[:4])) for r in L],F(11),F(20),F(20))
    print("rectangles",len(L),"pieces",np,"failing",len(bad),bad[:4],"nodes used",len(used),"of",len(N),"smallest surplus %.2e"%float(mn),"gaps",len(gap),gap[:3]); ok=not bad and not gap
    print("RESULT cover_3:","COMPLETE for the levels of the list" if ok else "NOT COMPLETE"); sys.exit(0 if ok else 1)

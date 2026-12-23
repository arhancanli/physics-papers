"""Program B for the lower certificates.  Own integer and Fraction arithmetic; positivity on [0,1] by Bernstein coefficients and
de Casteljau bisection.  It also tests the pointwise inequality of Lemma 3.2 at random (m, d1 m, d2 m), straight from the definition of
the energy density.  usage: python3 lower_b.py RESULT.json"""
import json,os,random,sys,math
from fractions import Fraction as Q
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__))
def add(p,q,f=1):
    r=[Q(0)]*max(len(p),len(q))
    for i,x in enumerate(p): r[i]+=x
    for i,x in enumerate(q): r[i]+=f*x
    return r
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q): r[i+j]+=x*y
    return r
def tcheb(n):  # T_n(2s-1) = T_{2n}(sqrt s): explicit coefficients
    if n==0: return [Q(1)]
    return [Q((-1)**(n-k)*n*2**(2*k)*math.factorial(n+k-1),math.factorial(n-k)*math.factorial(2*k)) for k in range(n+1)]
def comb_poly(cs,k0=0):
    r=[Q(0)]
    for k,v in enumerate(cs): r=add(r,tcheb(k+k0),Q(v,10**9))
    return r
def mean(l): return sum(2*x/(i+2) for i,x in enumerate(l))
def pos(p,maxdepth=40):
    n=len(p)-1; b=[sum(Q(comb(j,i),comb(n,i))*p[i] for i in range(j+1)) for j in range(n+1)]
    D=1
    for x in b: D=D*x.denominator//math.gcd(D,x.denominator)
    st=[([int(x*D) for x in b],0)]; cnt=0
    while st:
        c,d=st.pop(); cnt+=1
        if min(c)>0: continue
        if c[0]<=0 or c[-1]<=0 or d>maxdepth: return False,cnt
        L=[];R=[];w=c[:]
        for r in range(n+1):          # integer de Casteljau at 1/2, common factor 2^n
            L.append(w[0]<<(n-r)); R.append(w[-1]<<(n-r)); w=[w[i]+w[i+1] for i in range(len(w)-1)]
        st+=[(L,d+1),(R[::-1],d+1)]
    return True,cnt
def evalf(p,s):
    r=0.
    for x in reversed(p): r=r*s+float(x)
    return r
def raw(b,l,h,c,zero,rng,N=4000):
    # density + d1(g m2)-d2(g m1) - lam m.(P1xP2) - c, everything by finite definition; g(z)=b-z
    worst=1e9
    fb=lambda z:(lambda s:(s*evalf(b,s) if zero else evalf(b,s)))(math.sqrt(max(0,(1-z)/2)))
    db=[i*x for i,x in enumerate(b)][1:] or [0]
    for _ in range(N):
        z=rng.uniform(-.999,.999) if rng.random()<.7 else 1-10**rng.uniform(-5,-.5); ph=rng.uniform(0,2*math.pi); r=math.sqrt(1-z*z); m=(r*math.cos(ph),r*math.sin(ph),z)
        s=math.sqrt((1-z)/2); lam=evalf(l,s); bz=fb(z); bs=(evalf(b,s)+s*evalf(db,s)) if zero else evalf(db,s); g=bz-z; gz=-bs/(4*s)-1
        et=(z*math.cos(ph),z*math.sin(ph),-r); ep=(-math.sin(ph),math.cos(ph),0.)
        if rng.random()<.5: v=[rng.gauss(0,1) for _ in range(4)]
        else: # near the pointwise minimiser
            a=z*bz+(1-z*z)*(1-gz); d=1-lam*lam; Xo=-(a+lam*bz)/d; Yo=-(bz+lam*a)/d
            tt=(-math.sin(ph),math.cos(ph)); rr=(math.cos(ph),math.sin(ph)); v=[-Xo*tt[0],Yo*rr[0],-Xo*tt[1],Yo*rr[1]]; e=10**rng.uniform(-6,-1); v=[x+e*rng.gauss(0,1) for x in v]
        P1=[v[0]*et[i]+v[1]*ep[i] for i in range(3)]; P2=[v[2]*et[i]+v[3]*ep[i] for i in range(3)]
        curl=(P2[2],-P1[2],P1[1]-P2[0]); dens=.5*sum(x*x for x in P1+P2)+sum(m[i]*curl[i] for i in range(3))+h*(1-z)
        det=m[0]*(P1[1]*P2[2]-P1[2]*P2[1])+m[1]*(P1[2]*P2[0]-P1[0]*P2[2])+m[2]*(P1[0]*P2[1]-P1[1]*P2[0])
        worst=min(worst,dens+g*(P1[1]-P2[0])+gz*(P1[2]*m[1]-P2[2]*m[0])-lam*det-c)
    return worst
def build(o):
    h=Q(o['h']); ell=Q(o['ell']); c=Q(o['c'],10**6)
    b=comb_poly(o['b']); l=comb_poly(o['lam'],1); l=add(l,[ell-mean(l)]); assert mean(l)==ell
    db=[i*x for i,x in enumerate(b)][1:]
    if o['zero']: a=add(add(mul([1,0,-2],b),mul([1,0,-1],add(b,mul([0,1],db)))),[0,8,0,-8]); R=[4*h]; assert c==0
    else: a=add(add(mul([1,0,-2],b),mul([0,1,0,-1],db)),[0,0,8,0,-8]); R=[-2*c,0,4*h]
    W=add([Q(1)],mul(l,l),-1); return b,l,W,add(add(add(mul(W,R),mul(a,a),-1),mul(b,b),-1),mul(l,mul(a,b)),-2)
def check(o): b,l,W,P=build(o); p,n=pos(P); w,n2=pos(W); return bool(p and w),n,n2
if __name__=="__main__":
    res=[]; rng=random.Random(7); worst=1e9
    for o in json.load(open(HERE+'/certificates.json')):
        ok,n,n2=check(o); b,l,_,_=build(o); rw=raw(b,l,float(o['h']),o['c']/1e6,o['zero'],rng); ok=ok and rw>-1e-9; worst=min(worst,rw); res.append([o['h'],o['ell'],o['c'],ok])
        print(f"h={o['h']} ell={o['ell']} c={o['c']/1e6} {'holds' if ok else 'REFUSED'} pieces={n},{n2} smallest raw value={rw:.1e}",flush=True)
    if len(sys.argv)>1: json.dump(res,open(sys.argv[1],'w'))
    k=sum(r[3] for r in res); print('RESULT lower_b',k,'of',len(res),'certificates hold, smallest raw value %.1e'%worst,'OK' if k==len(res)==74 else 'FAIL')

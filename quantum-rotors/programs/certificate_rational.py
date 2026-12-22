# Certificate 2 of 2 (integers and fractions only, independent of the first). In the output, q is the phase density called varpi in the paper.
# Same statements and same four controls. hat w(n) comes from the event expansion by a positive Taylor recursion with one-sided rounding; positivity of q from the
# degree-7 polynomial P(c), c = cos chi: P(-1) > 0 plus an exact Bernstein-coefficient test of P on subintervals of [-1,1] (no Lipschitz grid).
from fractions import Fraction as F
from math import comb
Q=10**45
dn=lambda x: F((x.numerator*Q)//x.denominator,Q); up=lambda x: F(-((-x.numerator*Q)//x.denominator),Q)
def ex(x):
    k=0
    while x>F(1,2): x/=2;k+=1
    s=F(0);t=F(1)
    for j in range(34): s+=t;t=t*x/(j+1)
    lo,hi=dn(s),up(s+2*t)
    for _ in range(k): lo,hi=dn(lo*lo),up(hi*hi)
    return lo,hi
def exn(x): a,b=ex(x); return dn(1/b),up(1/a)
def slot(k,u,R=26,NT=8):
    c=4*u*k*R*R
    def series(rnd):
        v={0:F(1)}; tot={0:F(1)}; J=int(6*float(k+c))+70
        for j in range(1,J+1):
            w={}
            for m,x in v.items():
                w[m]=w.get(m,0)+x*(c-4*u*k*m*m)
                for e in(-1,1):
                    if abs(m+e)<=R: w[m+e]=w.get(m+e,0)+x*k/2
            v={m:rnd(x/j) for m,x in w.items()}
            for m,x in v.items(): tot[m]=tot.get(m,0)+x
        return tot,sum(v.values())
    lo,_=series(dn); hi,last=series(up); a,b=exn(c); f=F(1)
    for j in range(1,R+2): f*=k/j
    return [(lo[n]*a,(hi[n]+last)*b+2*f) for n in range(NT)]
def cheb(N):
    T=[[1],[0,1]]
    for n in range(2,N): 
        a=[0]+[2*x for x in T[-1]]; b=T[-2]+[0]*(len(a)-len(T[-2])); T.append([x-y for x,y in zip(a,b)])
    return T
def bern(p,a,b):                                        # Bernstein coefficients of p on [a,b]
    d=len(p)-1; q=[F(0)]*(d+1)                          # p(a+(b-a)t)
    for i,ci in enumerate(p):
        for j in range(i+1): q[j]+=ci*comb(i,j)*a**(i-j)*(b-a)**j
    return [sum(F(comb(i,j),comb(d,j))*q[j] for j in range(i+1)) for i in range(d+1)]
def verdict(name,facs,u,s,NT=8):
    if min(W[NT-1][0] for _,_,W in facs)<=0: print('  ',name,'weights not resolved: REFUSED'); return False
    nl=nu=F(1); r=[]
    for k,a,W in facs: nl*=W[0][0]; nu*=W[0][1]
    for n in range(NT):
        g=exn(s*n*n/2); dl=du=F(1)
        for k,a,W in facs: e=exn(4*u*a*n*n); dl*=e[0]*W[n][0]; du*=e[1]*W[n][1]
        r.append((dn(g[0]*nl/du),up(g[1]*nu/dl)))
    def t(n):
        z=exn(s*n*n/2)[1]*nu; h=1
        for j in range(2,n+1): h*=j
        for k,a,W in facs: z=z*h/(k/2)**n*ex(4*u*(a+k)*n*n)[1]
        return z
    t8,t9,t10=t(8),t(9),t(10)
    if not (t9<t8/2 and t10*t8<t9*t9): print('  ',name,'tail not controlled: REFUSED'); return False
    err=up(4*t8+2*sum(r[n][1]-r[n][0] for n in range(1,NT)))  # |T_n|<=1
    T=cheb(NT); p=[F(0)]*NT; p[0]=1-err
    for n in range(1,NT):
        for j,x in enumerate(T[n]): p[j]+=2*r[n][0]*x
    end=sum(c*(-1)**j for j,c in enumerate(p)); st=[(F(-1),F(1))]; low=None; cells=0
    if end<=0: print('  ',name,'q(pi) <=',round(float(end+2*err),7),'REFUSED'); return False
    while st:
        a,b=st.pop(); cells+=1; m=min(bern(p,a,b))
        if m>F(1,100) or m>=end*F(999,1000): low=m if low is None or m<low else low
        elif b-a<F(1,10**6): print('  ',name,'not resolved: REFUSED'); return False
        else: st+=[(a,(a+b)/2),((a+b)/2,b)]
    print('  ',name,'q >=',round(float(low),7),'q(pi) >=',round(float(end),7),'cells',cells,'positive'); return True
def run(k1,k2,u,s):
    w1=slot(k1,u); w2=slot(k2,u); ok=verdict('direct inner',[(k1,2*k2,w1)],u,s)&verdict('direct outer',[(k1,2*k2+k1,w1)],u,s)
    for x,y in((0,0),(0,k2),(k2,k2)): ok&=verdict('diagonal a=%s,%s'%(x,y),[(k2,F(x),w2),(k2,F(y),w2)],u,s)
    print('RESULT s',float(s),'k1',k1,'k2',k2,'U/J',u,'window*J',4*(k1+k2),'CERTIFIED' if ok else 'REFUSED')
if __name__=="__main__":
    print('theorem'); [run(F(5),F(7),F(1,400),F(x,100)) for x in (130,135,138)]
    print('controls'); [run(F(a),F(b),c,F(x,100)) for a,b,c,x in ((5,7,F(1,150),130),(2,7,F(1,400),130),(5,4,F(1,400),130),(5,7,F(1,400),120))]

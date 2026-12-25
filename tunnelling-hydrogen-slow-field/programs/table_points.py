# Certified upper bounds of 2 Xi for the table of the paper (ball arithmetic): for each gamma one rational pair (alpha,b) close to the best one.
import sys
from flint import arb,arb_series,ctx,fmpq
ctx.prec=160; ctx.cap=2
Q=lambda a,b=1: arb(fmpq(a,b))
def I(G,x): c=(1+G*G*x*x).sqrt(); a=(G*x+c).log(); return a/G,(c-1)/(G*G),(x*c/2-a/(2*G))/(G*G)
def tau(G,x): i0,i1,i2=I(G,x);p=1-x;return (i0-(p*p*i0+2*p*i1+i2))/2
def y(G,x): i0,i1,_=I(G,x);return (1-x)*i0+i1
# gamma*100, alpha*1e5, b*1e4
T=[(10,500,9990),(20,1902,9990),(30,4018,9990),(40,6615,9988),(50,9476,9982),(60,12440,9973),(75,16842,9936),(100,23630,9826),(125,29520,9636),(150,34545,9366),(170,38100,9080),(190,41115,8750)]
allok=True
for g_,a_,b_ in T:
    g,a,b=Q(g_,100),Q(a_,100000),Q(b_,10000);x=1-a
    l=1/(1+g*g*x*x).sqrt()-(g*x+(1+g*g*x*x).sqrt()).log()/g; S=tau(g,Q(1)); W=a*y(g,x)+tau(g,x); L=S-W; Xi=W+a**3/(3*b)
    N=lambda p: p*y(g,x)+tau(g/b,1-p)/b-W-(a-p)**2*(2*a+p)/(6*b)
    m=9;n=4000
    for j in range(n):
        lo,hi=a*Q(j,n),a*Q(j+1,n);mid=(lo+hi)/2;h=arb(0,1)*(a/(2*n));B=mid+h
        v=N(mid)+N(arb_series([B,1]))[1]*h
        m=min(m,float(v.lower()))
    ok=l>0 and L>0 and m>0 and g/b<Q(23,10)
    allok=allok and ok
    print('%.2f alpha=%.5f b=%.4f l=%.4f S-W_c=%.2e minN>=%.2e 2S=%s 2Xi<=%.6f gap %.2e %s'%(g_/100,a_/1e5,b_/1e4,float(l),float(L),m,(2*S).str(7,radius=False),float((2*Xi).upper())+5e-7,float((Xi/S-1).upper()),'OK' if ok else 'FAIL'))

print('RESULT table_points PASSED' if allok else 'RESULT FAIL'); sys.exit(0 if allok else 1)

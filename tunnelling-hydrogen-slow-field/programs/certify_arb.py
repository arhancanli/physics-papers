# Certificate, program 1 of 2 (ball arithmetic, closed forms, second-order Taylor boxes in gamma). Notation of Section 9 of the paper.
# With alpha(g) = g^2/(2+(27/10-g/2)g^2) and b(g) = 1-g^2/25 it proves for every gamma in [2/5,19/10]:
#   (C1) l(alpha) > 0,  (C2) S - W_c > 0,  (C3) N(p) > 0 for 0 <= p <= alpha,  (C4) 2S + 2 alpha^3/(3b) < 2/3,
# and for every G in [0,23/10], x in [0,1] condition (A) of Section 6.  gamma in (0,2/5]: certify_small_gamma.py.
# With the option --control the slope alpha is halved. This pair is not admissible, and the program must end with FAIL.
import sys
from flint import arb,arb_series,ctx,fmpq
CONTROL='--control' in sys.argv
ctx.prec=160; ctx.cap=3
Q=lambda a,b=1: arb(fmpq(a,b))
def asinh(u): return (u+(1+u*u).sqrt()).log()
def I(G,x):
    c=(1+G*G*x*x).sqrt(); a=asinh(G*x); return a/G,(c-1)/(G*G),(x*c/2-a/(2*G))/(G*G)
def tau(G,x):
    i0,i1,i2=I(G,x);p=1-x;return (i0-(p*p*i0+2*p*i1+i2))/2
def y(G,x): i0,i1,_=I(G,x);return (1-x)*i0+i1
def al(g): a=g*g/(2+(Q(27,10)-g/2)*g*g); return a/2 if CONTROL else a
def bb(g): return 1-g*g/25
def one(g): return g*0+1
def S(g): i0,_,i2=I(g,one(g)); return (i0-i2)/2
def ell(g):  # l(alpha)
    x=1-al(g); return 1/(1+g*g*x*x).sqrt()-asinh(g*x)/g
def L2(g): a=al(g); return S(g)-a*y(g,1-a)-tau(g,1-a)
def N(g,t):
    a,b=al(g),bb(g);p=t*a; return p*y(g,1-a)+tau(g/b,1-p)/b-a*y(g,1-a)-tau(g,1-a)-(a-p)**2*(2*a+p)/(6*b)
def closed(g): a=al(g);return 2*S(g)+2*a**3/(3*bb(g))
def ball(lo,hi): m=(lo+hi)/2;r=(hi-lo)/2;return arb(fmpq(m.p,m.q),0)+arb(0,1)*arb(fmpq(r.p,r.q)),arb(fmpq(m.p,m.q)),arb(0,1)*arb(fmpq(r.p,r.q))
def tay(f,lo,hi):  # enclosure of f on [lo,hi] by second order Taylor
    B,m,h=ball(lo,hi); c=f(arb_series([m,1])); d=f(arb_series([B,1])); return c[0]+c[1]*h+d[2]*h*h
g0,g1=fmpq(2,5),fmpq(19,10); n=1500; mi=[9,9]; gaps={}; mx=-9
for i in range(n):
    lo=g0+(g1-g0)*fmpq(i,n);hi=g0+(g1-g0)*fmpq(i+1,n)
    e=tay(ell,lo,hi);l=tay(L2,lo,hi);cl=tay(closed,lo,hi); s=tay(S,lo,hi)
    if not(e>0 and l>0 and cl<Q(2,3)): print('FAIL C1/C2/C4',lo,hi,e,l,cl);print('RESULT FAIL');sys.exit(1)
    mi[0]=min(mi[0],float(e.lower()));mi[1]=min(mi[1],float((l/(al(ball(lo,hi)[0]))**3).lower()));mx=max(mx,float(cl.upper()))
    r=float((cl/(2*s)-1).upper())
    for G in (fmpq(1,2),fmpq(1),fmpq(3,2),fmpq(19,10)):
        if hi<=G: gaps[str(G)]=max(gaps.get(str(G),0),r)
print('C1 min l(alpha) >= %.5f; C2 min (S-W_c)/alpha^3 >= %.5f; C4 max closed exponent <= %.6f < 2/3'%(mi[0],mi[1],mx)); print('C4 relative gap closed/(2S)-1 at most (gamma up to):',{k:'%.5f'%v for k,v in gaps.items()})
cnt=0;mn=9
def rec(lo,hi,tl,th,d):
    global cnt,mn
    cnt+=1
    B,m,h=ball(lo,hi);T,tm,k=ball(tl,th)
    c=N(m,tm); dg=N(arb_series([B,1]),T+0*arb_series([B,1]))[1]; dt=N(B+0*arb_series([T,1]),arb_series([T,1]))[1]
    v=c+dg*h+dt*k
    if v>0: mn=min(mn,float((v/(B*B)).lower())); return
    if d>14: print('FAIL C3',lo,hi,tl,th,v);print('RESULT FAIL');sys.exit(1)
    # split the direction with the larger contribution
    if float((dg*h).rad())>float((dt*k).rad()): q=(lo+hi)/2;rec(lo,q,tl,th,d+1);rec(q,hi,tl,th,d+1)
    else: q=(tl+th)/2;rec(lo,hi,tl,q,d+1);rec(lo,hi,q,th,d+1)
for i in range(60):
    for j in range(8): rec(g0+(g1-g0)*fmpq(i,60),g0+(g1-g0)*fmpq(i+1,60),fmpq(j,8),fmpq(j+1,8),0)
print('C3 N>0 on all boxes: %d boxes, min lower bound N/g^2 (box dependent) %.6f'%(cnt,mn))
# (A)
kk=Q(1,5);NG,NX=230,200;w=9;zm=-9
T0=[[None]*(NX+1) for _ in range(NG+1)];T2=[[None]*(NX+1) for _ in range(NG+1)]
for i in range(NG+1):
    for j in range(NX+1):
        G,x=Q(23*i,10*NG),Q(j,NX)
        if i==0: T0[i][j],T2[i][j]=x,x**3/3
        else: a=I(G,x);T0[i][j],T2[i][j]=a[0],a[2]
for i in range(NG):
    for j in range(NX):
        z=T0[i][j+1]/8-T2[i+1][j]/2;c=(1+(Q(23*(i+1),10*NG)*Q(j+1,NX))**2).sqrt()
        z=z.max(arb(0)) if hasattr(z,'max') else (z if z>0 else arb(0))
        w=min(w,float(((Q(1,8)-kk*kk/2)/c-z/(Q(j,NX)+kk)).lower()))
    zm=max(zm,float((T0[i][NX]/8-T2[i+1][NX]/2).upper()))
print('A margin >= %.6f ; z(G,1) <= %.6f on [0,2.3]'%(w,zm)); assert w>=0.0140 and zm<=-0.0007
print('table: gamma  2S=(2/3)g   2Xi   closed bound  relative gap(2Xi)')
for q in [(1,10),(1,5),(3,10),(2,5),(1,2),(3,5),(3,4),(1,1),(5,4),(3,2),(17,10),(19,10)]:
    g=Q(*q);a=al(g);X=2*(S(g)-L2(g)+a**3/(3*bb(g)));print('%.2f %s %s %s %.2e'%(q[0]/q[1],(2*S(g)).str(8,radius=False),X.str(8,radius=False),closed(g).str(8,radius=False),float((X/(2*S(g))-1).mid())))
print('RESULT certify_arb PASSED')

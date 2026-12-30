# Program 2, pair inequality, part 1 (written separately; interval arithmetic of mpmath, own formulas for the force, no Riccati functions, no quadrature library).
# (A) number of negative directions of H=-eps_h d^2+eps_h L/r^2+V : on every cell V+centrifugal is replaced by a constant lower bound; for given values at the nodes the minimum over the cell is explicit (cosh/sinh),
#     so H_low has as many negative directions as a block tridiagonal matrix (Sylvester: signs of the pivots).   (B) N_ts and eta by boxes with derivative bounds (own forward differentiation, order 2).
import sys, os, json, math, time; from mpmath import iv, mp
iv.prec=int(os.environ.get('PREC','90')); I=iv.mpf; HERE=os.path.dirname(os.path.abspath(__file__))
def dec(s): return I(s)
class J2: # value, first and second derivative as intervals
    __slots__=('v','d','e')
    def __init__(s,v,d=0,e=0): s.v=v; s.d=d; s.e=e
    def __add__(s,o): return J2(s.v+o.v,s.d+o.d,s.e+o.e) if isinstance(o,J2) else J2(s.v+o,s.d,s.e)
    __radd__=__add__
    def __mul__(s,o): return J2(s.v*o.v,s.d*o.v+s.v*o.d,s.e*o.v+2*s.d*o.d+s.v*o.e) if isinstance(o,J2) else J2(s.v*o,s.d*o,s.e*o)
    __rmul__=__mul__
    def __neg__(s): return J2(-s.v,-s.d,-s.e)
    def __sub__(s,o): return s+(-o if isinstance(o,J2) else -o)
def ex(x): t=iv.exp(x.v); return J2(t,t*x.d,t*(x.e+x.d*x.d))
def inv(x): t=1/x.v; return J2(t,-x.d*t*t,(2*x.d*x.d*t-x.e)*t*t)
h2m=dec('197.32705')**2/dec('939.56563'); m0=dec('134.9739')/dec('197.32705'); mb=(dec('134.9739')+2*dec('139.5675'))/3/dec('197.32705'); fope=dec('0.075')*(dec('134.9739')/dec('139.5675'))**2*dec('134.9739')/3
P={'c0':'-11.27028 3342.7664 1857.4367 0','l0':'0.12472 16.7780 9.0972 0','c1':'-7.62701 1811.5710 967.2603 1847.8059','l1':'0.06709 342.0669 185.4713 -615.2339','t1':'1.07985 0 -190.0949 -811.2040','b1':'-0.62697 -570.5571 -309.3605 819.1222','q1':'0.74129 9.3418 5.0652 -376.4384'}
P={k:[dec(z) for z in v.split()] for k,v in P.items()}
MAG=os.environ.get('MAG','1')=='1'; bm=dec('4.27'); km=-dec('197.32705')*dec('1.91304')**2/(4*dec('939.56563')*dec('137.03599')) # magnetic moment term, over hbar^2/M_n: km*(2/3 F_delta sigma.sigma + F_t/r^3 S12)
def FT(x): # F_t and two derivatives in x: F_t'=e^-x x^4(1+x)/144 >=0, so F_t is increasing: value from the two end points
    f=lambda z:1-(1+z*(1+z*(I(1)/2+z*(I(1)/6+z*(I(1)/24+z/144)))))*iv.exp(-z); a,b=f(I(x.v.a)),f(I(x.v.b)); e=iv.exp(-x.v); y=x.v; d1=e*y**4*(1+y)/144; d2=e*y**3*(4+4*y-y*y)/144; return J2(I([a.a,b.b]),d1*x.d,d2*x.d*x.d+d1*x.e)
def magn(r,ri): x=r*bm; return (x*x*(I(1)/48)+x*(I(1)/16)+I(1)/16)*ex(-x)*(bm**3*km*2/3),FT(x)*(ri*ri*ri)*km
def pot(S,J,ls,r): # list of lists of J2, in fm^-2
    ri=inv(r); g=1-ex(-(r*r)*dec('2.1')); g=J2(g.v,g.d,g.e) if isinstance(g,J2) else g
    def yt(m): e=ex(-(r*m)); z=ri*(1/m); y=e*z; return y*g,(y+3*y*z+3*(y*z)*z)*(g*g)
    y0,t0=yt(m0); _,tb=yt(mb); tt=tb*tb; w=inv(1+ex((r+(-dec('0.5')))*5)); x=r*mb
    f=lambda k:(tt*P[k][0]+(x*P[k][2]+x*x*P[k][3]+P[k][1])*w); y0=y0*fope; t0=t0*fope; ma=magn(r,ri) if MAG else None; y0=y0+ma[0]*h2m if MAG else y0; t0=t0+ma[1]*h2m if MAG else t0; M=[[None]*len(ls) for _ in ls]; ih=1/h2m
    if S==0: L=ls[0]; M[0][0]=(y0*(-3)+f('c0')+f('l0')*(L*(L+1)))*ih; return M
    ten=t0+f('t1'); base=y0+f('c1')
    for a,L in enumerate(ls):
        s=I(2) if L==J else (-I(2*J-2)/(2*J+1) if L<J else -I(2*J+4)/(2*J+1)); so=(J*(J+1)-L*(L+1)-2)//2; M[a][a]=(base+f('l1')*(L*(L+1))+ten*s+f('b1')*so+f('q1')*(so*so))*ih
    if len(ls)==2: o=ten*(6*iv.sqrt(I(J*(J+1)))/(2*J+1))*ih; M[0][1]=o; M[1][0]=o
    return M
def __rsub(a,x): return J2(a-x.v,-x.d,-x.e)
J2.__rsub__=lambda s,a: J2(a-s.v,-s.d,-s.e)
def cell(S,J,ls,a,b): # enclosure of V on [a,b]: value at the middle + second order Taylor
    c=(a+b)/2; h=(b-a)/2; m=pot(S,J,ls,J2(I(c),I(1),I(0))); R=pot(S,J,ls,J2(I([a,b]),I(1),I(0))); H=I([a,b])-I(c); H2=H*H/2; return [[m[i][j].v+m[i][j].d*H+R[i][j].e*H2 for j in range(len(ls))] for i in range(len(ls))]
def first(S,J,ls): # V>0 as a matrix on (0,.02]: 0<=Y<=2.1 r/m, 0<=T<=2.1^2 r (m^2r^2+3mr+3)/m^3 there
    r=I([0,'0.02']); z=lambda t:I([0,1])*t; y=z(dec('2.1')*dec('0.02')/m0)*fope; T=lambda m:z(dec('2.1')**2*dec('0.02')*(m*m*dec('0.0004')+3*m*dec('0.02')+3)/m**3); t0=T(m0)*fope; tt=T(mb)**2; w=1/(1+iv.exp((r-dec('0.5'))*5)); x=r*mb; f=lambda k:tt*P[k][0]+(P[k][1]+x*(P[k][2]+x*P[k][3]))*w
    if MAG: xm=bm*dec('0.02'); y=y+I([0,1])*km*h2m*bm**3*2/3*(I(1)/16+xm/16+xm*xm/48); t0=t0+I([0,1])*km*h2m*bm**3*xm*xm/720 # 0<=F_t/r^3<=b^3x^2/720
    if S==0: return lo(-3*y+f('c0')+ls[0]*(ls[0]+1)*f('l0'))>0
    D=[];ten=t0+f('t1')
    for L in ls: s=I(2) if L==J else (-I(2*J-2)/(2*J+1) if L<J else -I(2*J+4)/(2*J+1)); so=(J*(J+1)-L*(L+1)-2)//2; D.append(y+f('c1')+L*(L+1)*f('l1')+ten*s+so*f('b1')+so*so*f('q1'))
    if len(ls)==1: return lo(D[0])>0
    o=ten*6*iv.sqrt(I(J*(J+1)))/(2*J+1); return lo(D[0])>0 and lo(D[0]*D[1]-o*o)>0
def lo(x): return float(x.a)-abs(float(x.a))*1e-15
def up(x): return float(x.b)+abs(float(x.b))*1e-15
def grid(b1,b2):
    e=[0.02]
    while e[-1]<30: r=e[-1]; e.append(r+(b1 if r<1.2 else b2 if r<3 else b2*(r/3)**2))
    return e
def coef(k2h2): # c1=k coth(kh), c2=k/sinh(kh) times h, as functions of z=(kh)^2 (z may be negative, > -pi^2), interval in, interval out
    z=k2h2
    if lo(z)>0.01: s=iv.sqrt(z); e=iv.exp(s); f=iv.exp(-s); return s*(e+f)/(e-f),2*s/(e-f)
    A=I(0);B=I(0);t=I(1)  # cosh, sinh(s)/s by series, |z|<=.02.. (remainder <= 1e-25)
    for n in range(0,28): A+=t; B+=t/(2*n+1); t=t*z/((2*n+1)*(2*n+2))
    rem=I([-1,1])*I(2)**(-200); A+=rem; B+=rem; return A/B,1/B
def count(S,J,ls,eps,b1,b2):
    """number of negative pivots of the block tridiagonal matrix"""
    g=grid(b1,b2); d=len(ls); eps=dec(eps); prev=None; neg=0; carry=None # carry = contribution of the left cell to the node
    # (0,.02]: V>=0 there (part one, function small_r of the first program checks it; here: V(.02 cell) and monotone bound below) -> minimum over the first cell >= eps*(l+1)/r1 * u^2 (l=0: 1/r1)
    piv=[[eps*(ls[i]+1)/I(g[0]) if i==j else I(0) for j in range(d)] for i in range(d)]; worst=1e9
    for a,b in zip(g[:-1],g[1:]):
        V=cell(S,J,ls,a,b); h=I(b)-I(a); W=[[V[i][j]/eps+(I(ls[i]*(ls[i]+1))/(I(b)*I(b)) if i==j else 0) for j in range(d)] for i in range(d)]
        if d==1: z=I(lo(W[0][0]))*h*h; c1,c2=coef(z); D=[[eps*c1/h]]; O=[[eps*c2/h]]
        else: # constant symmetric matrix lower bound: middle - radius ; diagonalised in floating point, U made exactly orthogonal as a rotation (c,s) enclosed
            q=[[ (lo(W[i][j])+up(W[i][j]))/2 for j in range(2)] for i in range(2)]; rd=max(up(W[i][j])-lo(W[i][j]) for i in range(2) for j in range(2))+1e-9; t=0.5*math.atan2(2*q[0][1],q[0][0]-q[1][1]); T=I(t); c,s=iv.cos(T),iv.sin(T)
            A=[[W[0][0],W[0][1]],[W[0][1],W[1][1]]]; e0=c*c*A[0][0]+2*c*s*A[0][1]+s*s*A[1][1]; e1=s*s*A[0][0]-2*c*s*A[0][1]+c*c*A[1][1]; off=c*s*(A[1][1]-A[0][0])+(c*c-s*s)*A[0][1]; oo=max(abs(lo(off)),abs(up(off))); l0=I(lo(e0)-oo); l1=I(lo(e1)-oo)
            (p0,r0),(p1,r1)=coef(l0*h*h),coef(l1*h*h); f=eps/h; mk=lambda x,y:[[f*(c*c*x+s*s*y),f*c*s*(x-y)],[f*c*s*(x-y),f*(s*s*x+c*c*y)]]; D=mk(p0,p1); O=mk(r0,r1)
        P_=[[piv[i][j]+D[i][j] for j in range(d)] for i in range(d)]
        if d==1:
            x=P_[0][0]
            if lo(x)<=0<=up(x): return None
            neg+=up(x)<0; piv=[[D[0][0]-O[0][0]*O[0][0]/x]]
        else:
            de=P_[0][0]*P_[1][1]-P_[0][1]*P_[0][1]; tr=P_[0][0]+P_[1][1]
            if lo(de)<=0<=up(de): print('ambiguous at',a,de); return None
            if up(de)<0: neg+=1
            elif up(tr)<0: neg+=2
            Q=[[P_[1][1]/de,-P_[0][1]/de],[-P_[0][1]/de,P_[0][0]/de]]; OQ=[[sum(O[i][k]*Q[k][j] for k in range(2)) for j in range(2)] for i in range(2)]; piv=[[D[i][j]-sum(OQ[i][k]*O[j][k] for k in range(2)) for j in range(2)] for i in range(2)]; av=(piv[0][1]+piv[1][0])/2; piv[0][1]=piv[1][0]=av; md=lambda x:I((x.a+x.b)/2); wd=max((x.b-x.a) for r_ in piv for x in r_); wd=I(wd.b if hasattr(wd,'b') else wd)*4; piv=[[md(piv[i][j])-(wd if i==j else 0) for j in range(2)] for i in range(2)]; piv=[[I(piv[i][j].a) if i==j else md(piv[i][j]) for j in range(2)] for i in range(2)]  # smaller point matrix: the number of negative directions can only grow
    # beyond 30 fm: V >= -1e-6 e^{-.6(r-30)}, minimum >= -eps*.001: last pivot must exceed that
    if d==1: ok=lo(piv[0][0])>1e-4
    else: ok=lo(piv[0][0])>1e-4 and lo((piv[0][0]-I('0.0001'))*(piv[1][1]-I('0.0001'))-piv[0][1]*piv[0][1])>0
    return neg,ok,len(g),lo(piv[0][0])
if __name__=="__main__":
    t0=time.time(); b=float(sys.argv[1]) if len(sys.argv)>1 else .004; CH=[('1S0',0,0,[0],2,'0.0499'),('1D2',0,2,[2],1,'0.0499'),('3P0',1,0,[1],1,'0.0499'),('3P2',1,2,[1,3],2,'0.0499'),('3F4',1,4,[3,5],0,'0.05'),('3H6',1,6,[5,7],0,'0.05')]
    al=True
    for nm,S,J,ls,n,e in [c for c in CH if len(sys.argv)<3 or c[0] in sys.argv[2].split(',')]:
        r=count(S,J,ls,e,b,2*b); f0=first(S,J,ls); good=r is not None and r[0]<=n and r[1] and f0; al&=good; print(nm,'V>0 near 0',f0,'negative pivots',r,'allowed',n,'OK' if good else 'FAIL','t %.0f'%(time.time()-t0),flush=True)
    print('magnetic term',MAG); print('SECOND PROGRAM, COUNT','PASSED' if al else 'FAILED')

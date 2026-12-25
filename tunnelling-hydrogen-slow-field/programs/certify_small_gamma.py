# Exact rational arithmetic for gamma in (0,2/5] (Section 9 of the paper): (C1), (C2) with polynomials, (C3), (C4) with one number each.
# gamma in (0,2/5], exact rational arithmetic: l(alpha)>0 and S-W_c=int_0^alpha p l(p)dp>0 with alpha=g^2/(2+(27/10-g/2)g^2).
# l(p)=1/sqrt(1+g^2x^2)-asinh(gx)/g, x=1-p; 1/sqrt(1+w)>=1-w/2+3w^2/8-5w^3/16, asinh(u)<=u-u^3/6+3u^5/40.
from fractions import Fraction as Fr
from math import comb
def pm(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,z in enumerate(b): r[i+j]+=x*z
    return r
def pa(a,b): n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pw(a,n):
    r=[Fr(1)]
    for _ in range(n): r=pm(r,a)
    return r
# l_low as list over powers of p with coefficients polynomial in g
terms={(0,0):Fr(1),(0,1):Fr(-1),(2,2):Fr(-1,2),(2,3):Fr(1,6),(4,4):Fr(3,8),(4,5):Fr(-3,40),(6,6):Fr(-5,16)} # g^i x^j
co={}
for (i,j),c in terms.items():
    for k in range(j+1): co[(i,k)]=co.get((i,k),0)+c*comb(j,k)*(-1)**k   # g^i p^k
D=[Fr(2),Fr(0),Fr(27,10),Fr(-1,2)]
def subst(c,K):  # sum c[i,k] g^i alpha^k * D^K, alpha=g^2/D
    r=[Fr(0)]
    for (i,k),v in c.items():
        if v: r=pa(r,pm([Fr(0)]*(i+2*k)+[v],pw(D,K-k)))
    return r
def bern(p,h):  # Bernstein coefficients on [0,h]
    n=len(p)-1; return [sum(Fr(comb(i,k),comb(n,k))*p[k]*h**k for k in range(i+1)) for i in range(n+1)]
def strip(p):
    s=0
    while p[s]==0: s+=1
    while p[-1]==0: p=p[:-1]
    return s,p[s:]
h=Fr(2,5)
def positive(p,lo,hi,d=0):
    # p on [lo,hi]: shift then bernstein, subdivide
    n=len(p)-1; q=[sum(p[k]*comb(k,j)*lo**(k-j) for k in range(j,n+1)) for j in range(n+1)]
    B=bern(q,hi-lo)
    if min(B)>0: return True,1
    if d>12: return False,1
    m=(lo+hi)/2;a=positive(p,lo,m,d+1);b=positive(p,m,hi,d+1);return a[0] and b[0],a[1]+b[1]
for name,c in (('l(alpha)',co),('S-W_c',{(i,k+2):v/(k+2) for (i,k),v in co.items()})):
    p=subst(c,max(k for _,k in c)); s,q=strip(p); r=positive(q,Fr(0),h); assert r[0]; print(name,': factor g^%d, lowest coefficient (times D^K) %s, positive on [0,2/5]:'%(s,q[0]),r[0])
# C3 on (0,2/5], monotone in g: value of the bracket at g=2/5 with alpha<=g^2/2=2/25
a=Fr(2,25);g2=Fr(4,25);b=1-g2/25
# (1+g2)^(-3/2) >= 0.8003 : check 0.8003^2*(1.16)^3<1
r=Fr(8003,10000);assert r*r*(1+g2)**3<1
br=b*r*(1-a)**2*(2+a)/6/25-a*a/4-a**3/(75*b); print('C3 bracket at 2/5 (lower bound of N/g^2):',float(br)); assert br>0
v=-Fr(1,15)+3*g2/140+g2**2/(12*b); assert v<0; print('C4, (2S+2a^3/(3b)-2/3)/g^2 at 2/5 at most:',float(v))
print('RESULT certify_small_gamma PASSED')

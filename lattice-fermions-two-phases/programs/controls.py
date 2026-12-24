# Controls: false statements that the tests must reject. Exact fractions where possible, 4 x 2 torus, numpy.
import numpy as np, math, itertools
from fractions import Fraction as Fr
kap=Fr(7**7,8**6); bad=0
def must_fail(name,holds):
    global bad; bad+=bool(holds); print('%-86s %s'%(name,'holds, control BROKEN' if holds else 'fails, as it must'))
must_fail('decay with the constant 7: kappa G > 49/4 at G = 3.89',kap*Fr(389,100)>Fr(49,4))
lo=lambda G,W:(2-Fr(6,7)*W)*8*G/(8*G+2)-2*(W-1+Fr(1501,10000))
must_fail('8 G M^2 >= 0.10 at G = 3.9 with W = 1.25 instead of 1.24',lo(Fr(39,10),Fr(125,100))>=Fr(1,10))
L=(4,2); X=[(a,b) for a in range(4) for b in range(2)]; I={x:i for i,x in enumerate(X)}; V=8; eps=np.array([(-1)**(a+b) for a,b in X]); D=np.zeros((V,V)); B=[]
for i,x in enumerate(X):
    for mu in (0,1):
        y=list(x); y[mu]+=1; s=1
        if y[mu]==L[mu]: y[mu]=0; s=-1
        j=I[tuple(y)]; h=.5*s*(1 if mu==0 else (-1)**x[0]); D[i,j]+=h; D[j,i]-=h; B.append((i,j))
def Z(sub,G,m,D=D):                 # sum over sets of disjoint links, then a minor
    def rec(k,free):
        if k==len(B):
            f=[i for i in range(V) if free>>i&1]; return np.linalg.det(D[np.ix_(f,f)]+m*np.eye(len(f))) if f else 1.0
        i,j=B[k]; t=rec(k+1,free)
        return t+(G*rec(k+1,free&~(1<<i)&~(1<<j)) if free>>i&1 and free>>j&1 else 0)
    return rec(0,sum(1<<i for i in sub))
def pair(G,m):
    z=Z(range(V),G,m); c=np.array([0]+[Z([i for i in range(V) if i not in (0,j)],G,m)/z for j in range(1,V)]); return z,c
z,c=pair(12.0,0.0); w=0
for k in itertools.product(range(4),range(2)):
    E=2-math.cos(math.pi*k[0]/2)-math.cos(math.pi*k[1]); ph=np.array([math.cos(math.pi*(k[0]*x[0]/2+k[1]*x[1])) for x in X])
    if E>1e-9: w=max(w,(ph*c).sum()*2*12*E,-(ph*eps*c).sum()*2*12*E)
print('largest value of 2 G E(p) chat(p) and of its staggered partner at G = 12: %.4f (the bound is 1)'%w); assert w<=1
must_fail('infrared bound with 0.4 times the right-hand side',w<=.4)
must_fail('chessboard bound with 1.6 times Z^{1/V}',max(c[1:])*(1.6*z**(1/V))**2<=1)
DP=np.abs(D)                         # hopping without the staggered signs and without the minus sign of the way back
must_fail('non-negative weights without the staggered signs',min(np.linalg.det(DP[np.ix_(f,f)]) for r in range(2,9,2) for f in itertools.combinations(range(V),r))>=-1e-12)
print('RESULT controls','PASS' if bad==0 else 'FAIL')

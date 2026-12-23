"""usage: check_data.py VZero/Data.lean
Reads the data of the Lean proof as text and checks them in exact fractions, from their mathematical meaning and not from the Lean functions:
(1) the squares are squares; (2) conditions on the three-body coefficients; (3) four-body forms for all total degrees n <= 47; (4) the estimate for
n >= 48, evaluated in floating point at n = 48, ..., 90, 120, 200, 400 only; (5) the constant.  Control: the same with the prices A, B at 70 per cent.
The coefficient of a four-body term (function form) is the formula tc of VZero/Cross.lean; it is not derived here, it is proved there (gram_F).
Not part of the proof."""
import re,sys,math
from fractions import Fraction as F
from math import factorial as f, comb
s=open(sys.argv[1]).read()
An=int(re.search(r'def An : ℕ := (\d+)',s)[1]); Bn=int(re.search(r'def Bn : ℕ := (\d+)',s)[1])
thn=int(re.search(r'def thn : ℕ := (\d+)',s)[1]); Bcn=int(re.search(r'def Bcn : ℕ := (\d+)',s)[1])
E=2**180; blocks=[]
for m in re.finditer(r'def b\d+ : Blk := ⟨(-?\d+), (-?\d+), \[(.*?)\],\s*\[(.*?)\],\s*\[\[',s,re.S):
    Q=[tuple(map(int,q)) for q in re.findall(r'\((-?\d+), (\d+)\)',m[3])]
    P=[tuple(map(int,p)) for p in re.findall(r'⟨(-?\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩',m[4])]
    blocks.append((int(m[1]),int(m[2]),Q,P))
A=F(An,2**20); B=F(Bn,2**26); th=F(thn,E); T=F(sum(b[1] for b in blocks),E)
print('blocks',len(blocks),'entries',sum(len(b[3]) for b in blocks),'A',float(A),'B',float(B),'theta',float(th),'T',float(T))
assert F(Bcn,E)==B and th==F(1,2)-F(3,2)*A-6*B
print('constant Delta = 1 - T - (3/2)A - 4B =',float(1-T-F(3,2)*A-4*B), '> 1/3:',1-T-F(3,2)*A-4*B>F(1,3))
def psd(M):
    """exact LDL^T with pivoting on the diagonal"""
    M=[r[:] for r in M]; idx=list(range(len(M)))
    while idx:
        p=max(idx,key=lambda i:M[i][i])
        if M[p][p]<0: return False
        if M[p][p]==0: return all(M[i][j]==0 for i in idx for j in idx)
        idx.remove(p)
        for i in idx:
            r=M[i][p]/M[p][p]
            if r:
                for j in idx: M[i][j]-=r*M[p][j]
    return True
def run(A,B,th):
    ok={}
    # (1) z = sum over squares: Gram matrix symmetric, entry p.c = 2*offdiag or diag (the lists hold each pair once)
    g=True
    for t,cT,Q,P in blocks:
        n=11; M=[[F(0)]*n for _ in range(n)]; M[10][10]+=cT
        for c,q in Q: M[10][q]+=F(c,2); M[q][10]+=F(c,2)
        for c,a,D,b,e,x,_ in P:
            assert D-a==t and e-b==t
            M[a][b]+=F(c,2); M[b][a]+=F(c,2)
        g&=psd(M)
    ok['gram']=g
    # (2) for D != 1: coefficient of S_D (normalised weight |mm|^2/(D! 6^D)) from the squares <= 2(-1/2)^D + A (1-q) q^D
    r=True
    for D in range(0,60):
        if D==1: continue
        c=F(0)
        for t,cT,Q,P in blocks:
            for q,d in Q:
                if d==D: c+=F(q,E)*f(D)*6**D
            for q,a,DD,b,e,x,_ in P:
                if a==b and DD==D: c+=F(q,E)*f(a)*6**a*f(D)*6**D
        r&= c<=2*F(-1,2)**D+A*F(1,10)*F(9,10)**D
    ok['rows D<60']=r
    # (3),(4): form at total degree n in the normalised polynomials v_(d,n-d); price B (1-q)^2 q^n per unit vector
    # entry: c * a!6^a/((n-E)!12^(n-E)) * coeff_{u^a}[(u+2)^b (4u-1)^(n-E)]/3^(b+n-E) * <v_D, v_E>
    def cz(b,e,a): return sum(comb(b,i)*2**(b-i)*comb(e,a-i)*4**(a-i)*(-1)**(e-a+i) for i in range(0,min(a,b)+1) if a-i<=e)
    allP=[p for bl in blocks for p in bl[3]]
    def form(n):
        K={}
        for c,a,D,b,e,x,_ in allP:
            if D<=n and e<=n: K[D,e]=K.get((D,e),0)+F(c,E)*F(f(a)*6**a,f(n-e)*12**(n-e))*F(cz(b,n-e,a),3**(b+n-e))
        return K
    four=[]
    for n in range(0,48):
        K=form(n); pr=B*F(1,100)*F(9,10)**n
        if n<=20:   # symmetric under the exchange of the two outside particles: r,q coordinates -> even powers
            # v_d(u) for u=x/(..): pull back to y_m: v_(d,n-d) = 3^-n sum_m V[d][m] y_m with V from (1-z)^d (1+2z)^(n-d), even places
            def V(d):
                p=[F(1)]
                for _ in range(n-d): p=[(p[i] if i<len(p) else 0)+2*(p[i-1] if i else 0) for i in range(len(p)+1)]
                for _ in range(d): p=[(p[i] if i<len(p) else 0)-(p[i-1] if i else 0) for i in range(len(p)+1)]
                return [q/3**n for q in p[::2]]
            v=[V(d) for d in range(n+1)]; m=n//2+1; M=[[F(0)]*m for _ in range(m)]
            M[0][0]+=th/(f(n)*36**n)
            for d in range(n+1):
                w=pr/(f(d)*6**d*f(n-d)*12**(n-d))
                for i in range(m):
                    for j in range(m): M[i][j]+=w*v[d][i]*v[d][j]
            for (D,e),c in K.items():
                for i in range(m):
                    for j in range(m): M[i][j]-=c*(v[D][i]*v[e][j]+v[D][j]*v[e][i])/2
            if n>=1:    # v_(1,n-1)=0: test on the hyperplane by eliminating one coordinate
                k=max(range(m),key=lambda i:abs(v[1][i])); L=v[1]; J=[i for i in range(m) if i!=k]
                S=[[M[i][j]-L[i]/L[k]*M[k][j]-L[j]/L[k]*M[i][k]+L[i]*L[j]/L[k]**2*M[k][k] for j in J] for i in J]
                four.append(psd(S))
            else: four.append(psd(M))
        else:
            m=9; M=[[F(0)]*m for _ in range(m)]
            for d in range(m): M[d][d]+=pr/(f(d)*6**d*f(n-d)*12**(n-d))
            for (D,e),c in K.items(): M[D][e]-=c/2; M[e][D]-=c/2
            four.append(psd(M))
    ok['four-body n<=47']=all(four); ok['bad n']=[i for i,x in enumerate(four) if not x]
    # tail sample: exact operator bound sum |K_DE| sqrt(norms) <= B/100 (9/10)^n for n=48..90 (float comparison with margin)
    w=0
    for n in list(range(48,91))+[120,200,400]:
        t=0.
        for (D,e),c in form(n).items():
            t+=math.exp((math.log(abs(c.numerator))-math.log(c.denominator))+.5*(math.log(f(D)*6**D*f(n-D)*12**(n-D))+math.log(f(e)*6**e*f(n-e)*12**(n-e)))) if c else 0
        w=max(w,t/(float(B)/100*.9**n))
    ok['tail ratio max n=48..400']=f'{w:.2e}'
    return ok
ok=run(A,B,th); print('RESULT',ok)
red=run(A*F(7,10),B*F(7,10),th); print('CONTROL (prices A, B at 70 per cent)',red)
good=lambda r: r['gram'] and r['rows D<60'] and r['four-body n<=47'] and float(r['tail ratio max n=48..400'])<=1
passed=good(ok) and not good(red) and 1-T-F(3,2)*A-4*B>F(1,3)
print('RESULT check_data','PASS' if passed else 'FAIL'); sys.exit(0 if passed else 1)

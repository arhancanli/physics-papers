# Exact check of every step of the lemma "two equivalent electrons, every l >= 20, any radial function" and of the finite range l = 5 to 19 (hydrogenic n = l+1). usage: lemma_2.py LMAX [damage]
# h_k = <P_k(cos theta_12)> in the state S = 1, L = M = 2l-1 (determinant of m = l and m = l-1); F^k = Slater integrals; E(2l-1) = sum h_k F^k; mean over all triplets = F0 - (2l+1)/(2l) sum_{k>=2} (l k l;000)^2 F^k
import sys,os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from integrals import Rk,radnorm,F
from math import factorial as f
dmg=sys.argv[2] if len(sys.argv)>2 else ''
def tri(a,b,c): return F(f(a+b-c)*f(a-b+c)*f(-a+b+c),f(a+b+c+1))
def tj2(l,k,m,mp):   # returns (rational s, r) with 3j(l k l; -m, m-mp, mp) = s sqrt(r), without its sign factor (-1)^(l-k-mp)
    q=m-mp; s=sum(F((-1)**t,f(t)*f(l-k+t-m)*f(t-q)*f(k-t)*f(l-t+m)*f(k-t+q)) for t in range(max(0,k-l+m,q),min(k,l+m,k+q)+1))
    return s,tri(l,k,l)*f(l-m)*f(l+m)*f(k+q)*f(k-q)*f(l+mp)*f(l-mp)
def t0(l,k): g=l+k//2; return (-1)**g*F(f(g),f(g-l)**2*f(g-k))     # (l k l;000)=t0 sqrt(tri)
def diag(l,k,m):    # <l m|P_k(cos theta)|l m> (rational)
    s,r=tj2(l,k,m,m); return (-1)**((m+l-k-m)%2)*(2*l+1)*t0(l,k)*tri(l,k,l)*s*f(l-m)*f(l+m)*f(k)
def off2(l,k):      # |<l l|C^k_1|l l-1>|^2
    if k==0: return F(0)
    s,r=tj2(l,k,l,l-1); return (2*l+1)**2*t0(l,k)**2*tri(l,k,l)*s*s*r
LM=int(sys.argv[1]); ok=dict(h=[],contact=[],c2=[],mean=[],chain=[],hyd=[]); aboveF0=[]; aboveMean=[]
for l in range(2,LM+1):
    K=range(0,2*l+1,2); c={k:diag(l,k,l) for k in K}; h={k:c[k]*diag(l,k,l-1)-off2(l,k) for k in K}
    if dmg=='exch': h={k:c[k]*diag(l,k,l-1) for k in K}
    ok['h'].append(all(h[k]==c[k]**2*(1-F(k*(k+1),l)) for k in K)); ok['contact'].append(sum((2*k+1)*h[k] for k in K)==0); ok['c2'].append(c[2]==-F(l,2*l+3) and h[2]==F(l*(l-6),(2*l+3)**2))
    nn=radnorm(l+1,l)**2; X={k:Rk(k,l+1,l,l+1,l,l+1,l,l+1,l)/nn for k in K}; ok['hyd'].append(all(X[k]>X[k+2]>0 for k in K if k<2*l))
    E=sum(h[k]*X[k] for k in K); tr=X[0]-F(2*l+1,2*l)*sum(t0(l,k)**2*tri(l,k,l)*X[k] for k in K if k); 
    # mean over triplets, independent: average of J-K over all pairs m > m' (only for small l, slow)
    if l<=9:
        o=lambda k,m,mp: (lambda sr:(2*l+1)**2*t0(l,k)**2*tri(l,k,l)*sr[0]**2*sr[1])(tj2(l,k,m,mp)) if abs(m-mp)<=k else F(0)
        ok['mean'].append(sum(sum((diag(l,k,m)*diag(l,k,q)-o(k,m,q))*X[k] for k in K) for m in range(-l,l+1) for q in range(-l,m))/(l*(2*l+1))==tr)
    m=next(k for k in range(2,4*l,2) if k*(k+1)>l)
    if l>=20: ok['chain'].append(m>=6 and l*(l-6)*(2*m-4)>(2*l+3)**2 and E>X[0]>tr and E-X[0]>=X[2]*(h[2]-(1+5*h[2])/(2*m+1)))
    if E>X[0]: aboveF0.append(l)
    if E>tr: aboveMean.append(l)
print(f'l=2..{LM} {dmg}: '+'; '.join(f'{k}: {"all true" if all(v) else "FALSE at "+str(v.count(False))+" of "+str(len(v))} ({len(v)})' for k,v in ok.items()))
r=lambda a: f'{a[0]}..{a[-1]}' if a and a==list(range(a[0],a[-1]+1)) else str(a)
print(f'   hydrogenic: E(2l-1) > F0 for l = {r(aboveF0)}; E(2l-1) > mean of the triplets for l = {r(aboveMean)}')

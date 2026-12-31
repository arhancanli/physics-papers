# Lemma 4.3 and the table of Section 4.3, exact arithmetic, first program: two electrons in one subshell l, energies of all terms from traces over M_L (no 6j symbols).
# usage: lemma_1.py LMAX.   Radial functions: hydrogenic with n = l+1.   Control for every l: without the exchange terms the formula for h_k must fail.
from fractions import Fraction as Q
from math import factorial as F, comb
def pr(l,k,m,q):  # <l m|C^k_q|l m-q>: rational part r and radicand s with value^2; returns value^2 and, for q=0, the value
    def S(x,y,z):
        s=Q(0)
        for t in range(max(0,k-l-x,y),min(k,l-x,k+y)+1):
            d=[t,k-t,l-x-t,k+y-t,l-k+x+t,l-l-y+t]
            if min(d)<0: continue
            p=1
            for i in d:p*=F(i)
            s+=Q((-1)**t,p)
        return s
    D=Q(F(k)*F(2*l-k)*F(k),F(2*l+k+1))
    a=S(0,0,0); m2=m-q
    if abs(m2)>l: return Q(0),None
    b=S(-m,q,m2)
    A2=D*a*a*F(l)**4*F(k)**2; B2=D*b*b*F(l-m)*F(l+m)*F(k+q)*F(k-q)*F(l+m2)*F(l-m2)
    val=(2*l+1)*a*b*D*F(l)**2*F(k)*F(l-m)*F(l+m)*F(k) if q==0 else None
    return (2*l+1)**2*A2*B2,val
def Fk(l,k):
    n=l+1;a=2*l+2; s,t=a-k,a+k+1; N=s+t-1
    return Q(4,n)*Q(F(s-1)*F(t-1),F(a)**2)*Q(sum(comb(N,j) for j in range(t,N+1)),2**N)
import sys
bad=0
for l in range(1,int(sys.argv[1])+1):
    ks=range(0,2*l+1,2); c0={(k,m):pr(l,k,m,0)[1] for k in ks for m in range(-l,l+1)}
    sq={(k,m,q):pr(l,k,m,q)[0] for k in ks for m in range(-l,l+1) for q in range(-k,k+1) if abs(m-q)<=l}
    J=lambda k,a,b: c0[k,a]*c0[k,b]
    X=lambda k,a,b: sq.get((k,a,a-b),Q(0))
    pairs=lambda M:[(a,M-a) for a in range(-l,l+1) if abs(M-a)<=l and a>=M-a]
    tt=lambda M,k,x=1: sum((J(k,a,b)-x*X(k,a,b) for a,b in pairs(M) if a>b),Q(0))
    ts=lambda M,k: sum((J(k,a,b)+X(k,a,b) if a>b else J(k,a,b) for a,b in pairs(M)),Q(0))
    T={M:{k:tt(M,k) for k in ks} for M in range(0,2*l+2)}; U={M:{k:ts(M,k) for k in ks} for M in range(0,2*l+2)}
    f={L:{k:T[L][k]-T[L+1][k] for k in ks} for L in range(1,2*l,2)}; g={L:{k:U[L][k]-U[L+1][k] for k in ks} for L in range(0,2*l+1,2)}
    top=2*l-1; c={k:c0[k,l] for k in ks}; form={k:c[k]**2*(1-Q(k*(k+1),l)) for k in ks}; t={}
    t['h_k']=all(f[top][k]==form[k] for k in ks); t['sum rule']=sum((2*k+1)*f[top][k] for k in ks)==0; t['h_2']=f[top][2]==Q(l*(l-6),(2*l+3)**2)
    t['only odd L']=all(T[M][k]==T[M+1][k] for M in range(0,2*l,2) for k in ks) and all(U[M][k]==U[M+1][k] for M in range(1,2*l,2) for k in ks)
    mean={k:sum((2*L+1)*f[L][k] for L in f)/Q(l*(2*l+1)) for k in ks}
    t['mean']=mean[0]==1 and all(mean[k]<0 and mean[k]**2==Q(1,4*l*l)*pr(l,k,0,0)[0] for k in ks if k)   # (l k l;000)^2 = <l0|C^k_0|l0>/(2l+1)
    V={k:Fk(l,k) for k in ks}; t['F^k decreasing']=all(V[k]>V[k+2]>0 for k in ks if k<2*l)
    E={L:sum(f[L][k]*V[k] for k in ks) for L in f}; Es={L:sum(g[L][k]*V[k] for k in ks) for L in g}; lo=min(E,key=E.get); d=E[top]-E[lo]
    t['first rule']=min(Es.values())>E[lo]; t['second rule']=(lo==top)==(l<=4) and (l<=4 or d>0)
    if l>=20:
        m=next(k for k in range(2,4*l,2) if k*(k+1)>l); br=f[top][2]-(1+5*f[top][2])/(2*m+1); t['chain (c), (d)']=m>=6 and br>0 and E[top]-V[0]>=V[2]*br
    ok=all(t.values()); bad+=not ok
    print(f"l={l} {'ok' if ok else 'FAIL '+str([k for k,v in t.items() if not v])}: lowest triplet L={lo}, largest L={top}, E({top})-E({lo})={float(d):.4e}{' = '+str(d) if l in (5,6) else ''}{'; E(7)-E(5) = '+str(E[7]-E[5]) if l==4 else ''}; lowest singlet higher by {float(min(Es.values())-E[lo]):.4e}; mean of the triplets below E({top}): {sum(mean[k]*V[k] for k in ks)<E[top]}")
    print(f"CONTROL l={l} exchange left out: {'refused' if any(tt(top,k,0)!=form[k] for k in ks) else 'ACCEPTED'}",flush=True)
print('RESULT ok' if not bad else 'FAIL')

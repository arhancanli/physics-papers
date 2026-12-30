#!/usr/bin/env python3
"""A = 5 and A = 15, attraction exp(-lam r^2), kap = lam/(1+lam) in (0,1): the second-order mean-field energy selects the pure real orbital.
sum_N z^N |P_N f|^2 = <f|z^H|f> (Mehler kernel) is a polynomial in kap and w = z^2 over a power of q = (1+kap)^2 - kap^2 w; positivity by Bernstein coefficients.
Weights: tr G_sp^2 = x, tr G_sp G_sp^T = y, energy const + cx x + cy y; needed cy > 0 and cx + cy > 0."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

from fractions import Fraction as Fr
from math import comb
from itertools import product
bad=0
def ok(n,c):
    global bad; print(("PASS " if c else "FAIL ")+n); bad+=(not c)
# polynomials in (k,w): dict (i,j)->Fraction
def add(p,q,s=1):
    r=dict(p)
    for a,x in q.items():
        r[a]=r.get(a,0)+s*x
        if r[a]==0: del r[a]
    return r
def mul(p,q):
    r={}
    for (a,b),x in p.items():
        for (c,d),y in q.items(): r[a+c,b+d]=r.get((a+c,b+d),0)+x*y
    return {k:v for k,v in r.items() if v!=0}
sc=lambda p,c:{k:v*c for k,v in p.items()} if c else {}
one={(0,0):Fr(1)}; k={(1,0):Fr(1)}; w={(0,1):Fr(1)}
q=add(mul(add(one,k),add(one,k)),mul(mul(k,k),w),-1)
# covariances: <x_a x_b> = d_ab u/(2q), u = 1+k(1-w); <x_a y_b> = d_ab z/(2q)
u=add(add(one,k),mul(k,w),-1)
def pos(p):       # p>0 on (0,1)^2 (closed square after removing factors), bisecting Bernstein
    def rec(p,d):
        m=max(a for a,_ in p); n=max(b for _,b in p); c=[[p.get((i,j),Fr(0)) for j in range(n+1)] for i in range(m+1)]
        b=[[sum(Fr(comb(i,s)*comb(j,t),comb(m,s)*comb(n,t))*c[s][t] for s in range(i+1) for t in range(j+1)) for j in range(n+1)] for i in range(m+1)]
        if min(min(r) for r in b)>0: return True
        if min(b[0][0],b[m][0],b[0][n],b[m][n])<=0 or d>16: return False
        def sub(p,ax,half):
            r={}
            for (i,j),x in p.items():
                e=(i,j)[ax]
                for s in range(e+1):
                    co=x*comb(e,s)*Fr(1,2)**e*(1 if half==0 else 1) if half==1 else (x*Fr(1,2)**e if s==e else 0)
                    if co: kk=(s,j) if ax==0 else (i,s); r[kk]=r.get(kk,0)+co
            return {a:b for a,b in r.items() if b!=0}
        return all(rec(sub(p,d%2,h),d+1) for h in (0,1))
    return rec(p,0)
def wick(xs,ys):   # xs, ys: lists of axes ; returns polynomial P with value = z^{parity} P /(2q)^{(len)/2}, power of z counted as w^{floor}
    tot={}
    def go(l,p,nz):
        nonlocal tot
        if not l: tot=add(tot,mul(p,{(0,nz//2):Fr(1)})); return
        a=l[0]
        for i in range(1,len(l)):
            if l[i][1]==a[1]:
                same=l[i][0]==a[0]; go(l[1:i]+l[i+1:],mul(p,u) if same else p,nz+(not same))
    go([('x',a) for a in xs]+[('y',a) for a in ys],one,0); return tot
# psi given as 3x4 integer Gaussian matrix / sqrt(norm)
cm=lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]); cj=lambda a:(a[0],-a[1])
O=(0,0); real=[[O]*4,[O]*4,[(1,0),O,O,O]]; circ=[[(1,0),O,O,O],[(0,1),O,O,O],[O]*4]; tri=[[(1,0),O,O,O],[O,(1,0),O,O],[O,O,(1,0),O]]
def funcs(psi,shell):
    """F = polynomial in x with coefficients (re,im) poly in k ; returned as list of dict monomial(axes tuple sorted)->(re,im), common factor dropped, norm of psi divided at the end"""
    nn=sum(a[0]**2+a[1]**2 for r in psi for a in r); S=[[sum(cm(psi[a][s],cj(psi[b][s]))[0] for s in range(4)) for b in range(3)] for a in range(3)]
    k2=sc(mul(k,k),2); k1=sc(k,2); mk=add(one,k,-1); out=[]
    def put(f,ax,c,p):
        ax=tuple(sorted(ax)); r=f.setdefault(ax,[{},{}])
        if c[0]: r[0]=add(r[0],sc(p,Fr(c[0],nn)))
        if c[1]: r[1]=add(r[1],sc(p,Fr(c[1],nn)))
    for c in (range(3) if shell=='p' else (None,)):
        for s1 in range(4):
            for s2 in range(4):
                f={}; ext=() if c is None else (c,)
                if s1==s2:
                    for a in range(3):
                        for b in range(3): put(f,ext+(a,b),(S[a][b],0),k2)
                    put(f,ext,(nn,0),mk)
                for a in range(3):
                    for b in range(3):
                        cc=cm(psi[a][s1],cj(psi[b][s2])); cc=(-cc[0],-cc[1])
                        if cc==O: continue
                        if c is None: put(f,(a,b),cc,k1)
                        else:
                            put(f,(a,b,c),cc,k2)
                            if b==c: put(f,(a,),cc,mk)
                out.append(f)
    return out
def theta(psi,shell):   # sum <F|z^H|F> * (2q)^deg , deg = 2 (s) or 3 (p) ; (p: times 2/z)
    deg=2 if shell=='s' else 3; tot={}
    q2=sc(q,2)
    for f in funcs(psi,shell):
        it=list(f.items())
        for ax,(r1,i1) in it:
            for bx,(r2,i2) in it:
                co=add(mul(r1,r2),mul(i1,i2)) if (r1 or i1) else {}
                if not co: continue
                W=wick(list(ax),list(bx)); m=(len(ax)+len(bx))//2
                for _ in range(deg-m): W=mul(W,q2)
                tot=add(tot,mul(co,W))
    return tot
at0=lambda p:{(a,b):x for (a,b),x in p.items() if b==0}
def quot_w(p): assert all(b>=1 for _,b in p); return {(a,b-1):x for (a,b),x in p.items()}
def strip(p):
    while min(a for a,_ in p)>0: p={(a-1,b):x for (a,b),x in p.items()}
    return p
opk2=mul(add(one,k),add(one,k)); kk=mul(mul(k,k),w)
for shell in ('s','p'):
    R,C,T=(theta(x,shell) for x in (real,circ,tri)); half=Fr(7,2) if shell=='s' else Fr(9,2)
    for name,D in (("cy",add(R,C,-1)),("cx+cy",sc(add(R,T,-1),Fr(3,2)))):
        D0=at0(D)      # subtract the lowest quanta (occupied): D(k,w) - D0(k) (1-s)^half , s = k^2 w/(1+k)^2
        d2=half*(half-1)/2
        # bounds of (1-s)^half: 1 - half s <= . <= 1 - half s + d2 s^2 ; multiply by (1+k)^4
        up=add(add(mul(opk2,opk2),sc(mul(kk,opk2),half),-1),sc(mul(kk,kk),d2)); lo=add(mul(opk2,opk2),sc(mul(kk,opk2),half),-1)
        P=[add(mul(D,mul(opk2,opk2)),mul(D0,b),-1) for b in (up,lo)] if D0 else [mul(D,mul(opk2,opk2))]
        r=[pos(strip(quot_w(p))) for p in P]; good=all(r)
        ok(f"occupied 1{shell} -> higher shells, {name} > 0 for every range (integrand positive for 0<kap<1, 0<z<1)",good)
        if shell=='s' and name=='cy': print("      polynomial:",{a:str(b) for a,b in strip(quot_w(D)).items()})
print("RESULT","ALL PASS" if bad==0 else f"{bad} FAIL")

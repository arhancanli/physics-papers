#!/usr/bin/env python3
"""Hard-sphere gas, viscosity (ELL=2) and heat conduction (ELL=1): third program, a control of the two others.
It shares no formula with them except the definition of the operator L (diameter 1, unit Gaussian M, kernel ((v-v1).w)_+).
Matrix of L from the generating function h_p(v) = exp(p.v - p^2/2): with P=p^2, Q=q^2, y=p.q
  <h_p, L h_q> = 4 sqrt(pi) e^{-(P+Q)/4+y/2} [ F((P+Q+2y)/4) + F((P+Q-2y)/4) - 2 S(P,Q) ],
  F = 1F1(2;3/2;.),  S = sum_{a,b} (a+b+1)! P^a Q^b / ((2a+1)! (2b+1)!).
Its coefficients give L in the orthonormal Hermite (Sonine) functions e_0, e_1, ... of the sector.
Residual: |S - L phi|^2 = sum_s <e_s, S - L phi>^2 (Parseval), so every partial sum is a bound from below for the residual that the
two other programs compute from the explicit function L phi.    usage: third.py NT ELL BIG"""
import sys, resource
from math import factorial as f
from flint import fmpq, arb, arb_mat, ctx
ctx.dps=90; NT,ELL,BIG=map(int,sys.argv[1:4])
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: sys.exit("STOP memory %.0f MB"%m)
    return m
def leg(k,l):                                  # x^k = sum_l leg(k,l) P_l(x)
    if k<l or (k-l)%2: return fmpq(0)
    j=(k-l)//2; d=1
    for t in range(1,k+l+2,2): d*=t
    return fmpq((2*l+1)*f(k),2**j*f(j)*d)
def table(N,l):
    K=2*N+l; phi=[fmpq(1)]
    for n in range(2*K+2): phi.append(phi[-1]*fmpq(2+n)/(fmpq(3,2)+n)/(n+1))
    T={}
    for k in range(K+1):
        for a in range((K-k)//2+1):
            for b in range((K-k)//2+1):
                n=a+b+k; c=fmpq(0)
                if k%2==0: c+=2*phi[n]*fmpq(f(n)*2**k,f(a)*f(b)*f(k)*4**n)
                if k==0: c-=2*fmpq(f(n+1),f(2*a+1)*f(2*b+1))
                T[a,b,k]=c
    for ax,r in ((0,fmpq(-1,4)),(1,fmpq(-1,4)),(2,fmpq(1,2))):
        e=[r**j/f(j) for j in range(K+1)]; R={}
        for key in T:
            s=fmpq(0); q=list(key)
            for j in range(key[ax]+1): q[ax]=key[ax]-j; s+=e[j]*T[tuple(q)]
            R[key]=s
        T=R; mem()
    return T
def matrix(N,l):
    T=table(N,l)
    C=[[sum((T[(2*r+l-k)//2,(2*s+l-k)//2,k]*leg(k,l) for k in range(l,2*min(r,s)+l+1,2)),fmpq(0)) for s in range(N+1)] for r in range(N+1)]
    return C,[leg(2*r+l,l)/f(2*r+l) for r in range(N+1)]
C,_=matrix(3,0); print("mass and energy: rows 0 and 1 of the sector l=0 vanish:",all(C[r][s]==0 for r in(0,1) for s in range(4)))
C,D=matrix(BIG,ELL); i0=2-ELL; rp=arb.pi().sqrt()
print("unsymmetric entries:",sum(C[r][s]!=C[s][r] for r in range(BIG+1) for s in range(r)),"" if ELL==2 else " momentum: row 0 vanishes: %s"%all(C[0][s]==0 for s in range(BIG+1)))
norm=arb(1) if ELL==2 else arb(5)/2            # |source|^2
M=[[arb(C[i0+r][i0+s])/arb(D[i0+r]*D[i0+s]).sqrt()*4*rp for s in range(BIG+1-i0)] for r in range(BIG+1-i0)]
for n in range(1,NT+1):
    x=arb_mat([[M[r][s] for s in range(n)] for r in range(n)]).solve(arb_mat(n,1,[1]+[0]*(n-1)))
    if n in (1,2,3,4,8) or n>=NT-1:
        t=arb(0); part=[]
        for s in range(n,len(M)):
            t+=sum((M[s][k]*x[k,0] for k in range(n)),arb(0))**2*norm; part.append(t)
        print("N=%2d lower %s  |r|^2 > %s (%d terms), %s (all %d)"%(n,(x[0,0]*norm).str(18,radius=False),part[len(part)//2].str(7,radius=False),len(part)//2+1,part[-1].str(7,radius=False),len(part)))
print("peak MB %.0f"%mem())

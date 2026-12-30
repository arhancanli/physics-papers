#!/usr/bin/env python3
"""Ball arithmetic (python-flint): explicit interval of coupling for A = 8 and A = 12 nucleons in an oscillator well,
H = sum (p^2+x^2)/2 - g sum exp(-lam (xi-xj)^2).   usage: python3 -I -B weak_well.py [LAMBDA(rational) NTERMS]
F_L(z) = <psi_L| V z^(H0-E0) V |psi_L> = sum a_k z^k ; a_0 = e_L^2, s_L = sum_{k>=1} a_k / k ; tail from F_L(1) = <V^2>."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import sys, itertools
from fractions import Fraction as Fr
from flint import arb, arb_series, fmpq, ctx
lamF=Fr(sys.argv[1]) if len(sys.argv)>1 else Fr(1); K=int(sys.argv[2]) if len(sys.argv)>2 else 16; ctx.prec=200; ctx.cap=K+3
q_=lambda f: arb(fmpq(f.numerator,f.denominator))
lam=q_(lamF); half=arb(1)/2
def model(z):
    """tables of one-dimensional elements as functions of z (series or ball)"""
    one=z*0+1; w=one-z*z
    # two-body, both forces on the same pair
    q=one/(w*(16*lam*lam)+(4+16*lam)); d=w*(4*lam)+2; p2=2*q.sqrt()
    Rr=[[half*one,half*z],[half*z,half*one]]; rr=[[q*d,2*z*q],[2*z*q,q*d]]
    # order x,y,x',y'
    C2=[[None]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s=Rr[i//2][j//2]; t=rr[i//2][j//2]; C2[i][j]=(s+t)*half if i%2==j%2 else (s-t)*half
    l1=lam/(1+lam); q3=one/(w*(4*l1*l1)+(4+8*l1)); d3=w*(2*l1)+2; p3=4*q3.sqrt()/(2+2*lam)
    B=[[q3*d3,2*z*q3],[2*z*q3,q3*d3]]            # x1,x1'
    C3=[[None]*4 for _ in range(4)]              # order x1,x2,x3,x1'
    idx=[(0,1,0),(0,l1,1),(1,l1,1),(1,1,0)]      # (which centre, factor, noise)
    for i in range(4):
        for j in range(4):
            v=B[idx[i][0]][idx[j][0]]*(idx[i][1]*idx[j][1])
            if i==j and idx[i][2]: v=v+one/(2+2*lam)
            C3[i][j]=v
    # static two-body force
    qs=1/(1+2*lam); Cs=[[(half+half*qs)*half,(half-half*qs)*half],[(half-half*qs)*half,(half+half*qs)*half]]
    def wick(C,l,one=one):
        if not l: return one
        r=one*0
        for k in range(1,len(l)): r=r+C[l[0]][l[k]]*wick(C,l[1:k]+l[k+1:],one)
        return r
    def T2(a,b,c,e):
        l=[0]*a+[1]*b+[2]*c+[3]*e
        return None if len(l)%2 else p2*wick(C2,l)*(1<<(len(l)//2))
    def T3(a,b,c,d_,e,f):   # bra a(x1) b(x2) c(x3) ; ket d(x1') e(x2) f(x3) ; v12 left, v13 right
        l=[0]*a+[1]*b+[2]*c+[3]*d_+[1]*e+[2]*f
        return None if len(l)%2 else p3*wick(C3,l)*(1<<(len(l)//2))
    def Ts(a,b,c,e):
        l=[0]*a+[1]*b+[0]*c+[1]*e
        return None if len(l)%2 else qs.sqrt()*wick(Cs,l,arb(1))*(1<<(len(l)//2))
    t2={k:T2(*k) for k in itertools.product((0,1),repeat=4)}; t3={k:T3(*k) for k in itertools.product((0,1),repeat=6)}; ts={k:Ts(*k) for k in itertools.product((0,1),repeat=4)}
    return one,t2,t3,ts
Q=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]; nq=[0,1,1,1]
def el(t,ix,cache):
    if ix in cache: return cache[ix]
    r=1
    for d in range(3):
        x=t[tuple(Q[i][d] for i in ix)]
        if x is None: r=None; break
        r=x*r
    cache[ix]=r; return r
def perms(k):
    for p in itertools.permutations(range(k)):
        seen=set(); cyc=0
        for i in range(k):
            if i not in seen:
                cyc+=1; j=i
                while j not in seen: seen.add(j); j=p[j]
        yield p,(-1)**(k-cyc)*4**cyc
def expect(G,z,zpow):
    """G: dict (a,b)->(re,im) Fractions, density matrix sum u_a conj(u_b). returns e=<V>, F(z)*z^2"""
    one,t2,t3,ts=MODEL
    ent=list(G.items())
    def run(k,fun,shift):
        coef={}
        for p,s in perms(k):
            for ch in itertools.product(ent,repeat=k):   # factor i: G[ket_i, bra_{p(i)}]
                ket=[c[0][0] for c in ch]; bra=[None]*k
                for i in range(k): bra[p[i]]=ch[i][0][1]
                re,im=Fr(s),Fr(0)
                for c in ch: re,im=re*c[1][0]-im*c[1][1],re*c[1][1]+im*c[1][0]
                key=tuple(bra)+tuple(ket); o=coef.get(key,(0,0)); coef[key]=(o[0]+re,o[1]+im)
        tot=None; imag=None
        for key,(re,im) in coef.items():
            if re==0 and im==0: continue
            v=fun(key)
            if v is None: continue
            sh=shift(key); v=v*zpow(sh+2)
            tot=v*q_(re) if tot is None else tot+v*q_(re)
            if im!=0: imag=v*q_(im) if imag is None else imag+v*q_(im)
        return tot,imag
    c2,c3,cs={},{},{}
    e,_=run(2,lambda k:el(ts,k,cs),lambda k:-2); e=e*half
    A2=run(2,lambda k:el(t2,k,c2),lambda k:-(nq[k[2]]+nq[k[3]]))
    A3=run(3,lambda k:el(t3,k,c3),lambda k:nq[k[2]]-nq[k[3]]-nq[k[5]])
    def f4(k):
        a=el(ts,(k[0],k[1],k[4],k[5]),cs); b=el(ts,(k[2],k[3],k[6],k[7]),cs)
        return None if a is None or b is None else a*b*one
    A4=run(4,f4,lambda k:nq[k[2]]+nq[k[3]]-nq[k[6]]-nq[k[7]])
    return e,A2[0]*half+A3[0]+A4[0]*(half*half)
def density(A,t):
    n=1+t*t; uu={(1,1):(1/n,Fr(0)),(1,2):(Fr(0),-t/n),(2,1):(Fr(0),t/n),(2,2):(t*t/n,Fr(0))}
    if A==12:
        uu={k:((1 if k[0]==k[1] else 0)-v[0],-v[1]) for k,v in uu.items()}; uu[3,3]=(Fr(1),Fr(0))
    uu[0,0]=(Fr(1),Fr(0)); return {k:v for k,v in uu.items() if v!=(0,0)}
def toL(vals):     # values at t=0,1/2,1 -> values at L=0,2,4 ; weights w0=S^2/5, w2=4S/7, S=((1-t^2)/(1+t^2))^2  (checked: <L^2>=8+12(1-S))
    M=[]
    for t in (Fr(0),Fr(1,2),Fr(1)):
        S=((1-t*t)/(1+t*t))**2; w0=S*S/5; w2=(20*(1-w0)-8-12*(1-S))/14; M.append([w0,w2,1-w0-w2])
    # solve exactly (3x3)
    M=[r+[Fr(int(i==j)) for j in range(3)] for i,r in enumerate(M)]
    for i in range(3):
        p=next(r for r in range(i,3) if M[r][i]!=0); M[i],M[p]=M[p],M[i]; M[i]=[x/M[i][i] for x in M[i]]
        for r in range(3):
            if r!=i: M[r]=[x-M[r][i]*y for x,y in zip(M[r],M[i])]
    inv=[r[3:] for r in M]
    return [sum((vals[j]*q_(inv[i][j]) for j in range(3)),arb(0)) for i in range(3)]
z=arb_series([0,1]); u1=arb(1)
import pickle; out={}
for A in (8,12):
    dens=[density(A,t) for t in (Fr(0),Fr(1,2),Fr(1))]
    MODEL=model(u1); one_=[expect(G,u1,lambda k:arb(1)) for G in dens]
    e=toL([x[0] for x in one_]); V2=toL([x[1] for x in one_])
    MODEL=model(z); ser=[expect(G,z,lambda k:arb_series([0]*k+[1]))[1] for G in dens]
    neg=[max(abs(float(s[i].mid()))+float(s[i].rad()) for s in ser) for i in (0,1)]
    a=[toL([s[k+2] for s in ser]) for k in range(K+1)]          # a[k][L]
    print(f"A={A} lam={lamF}: coefficients of z^-2, z^-1 vanish: {neg[0]:.1e} {neg[1]:.1e};  odd coefficients max {max(abs(float(a[k][l].mid())) for k in range(1,K+1,2) for l in range(3)):.1e}; |a_0-e^2| {max(abs(float((a[0][l]-e[l]**2).mid())) for l in range(3)):.1e}")
    s_lo,s_hi=[],[]
    for l in range(3):
        S=sum((a[k][l]/k for k in range(2,K+1,2)),arb(0)); rest=V2[l]-sum((a[k][l] for k in range(0,K+1,2)),arb(0))
        s_lo.append(S.lower()); s_hi.append((S+rest.upper()/(K+2)).upper())
        print(f"   L={2*l}: e = {e[l].str(12)}  Var V = {(V2[l]-e[l]**2).str(10)}  2hw part {a[2][l].str(8)}  s in [{S.lower().str(9)}, {s_hi[-1].str(9)}]  rest {rest.str(4)}")
    out[A]=(e,s_lo,s_hi)
    N=A*(A-1)//2
    def bounds(g,l):   # enclosure of (E0-E_L)/g : e + g s theta
        g=q_(g); up=e[l]+g*s_hi[l]/(1-g*N/2+g*e[l]/2)       # 1/(1-g(N-eps)/2), eps>=e_L
        lo=e[l]+g*s_lo[l]/(1+g*up/2)
        return lo.lower(),up.upper()
    lin=max(abs(float(((a[k][0]-a[k][2])*3-(a[k][0]-a[k][1])*10).mid())) for k in range(1,K+1)); big=max(abs(float((a[k][0]-a[k][2]).mid())) for k in range(1,K+1))
    print(f"   every coefficient a_k, k>=1, is linear in L(L+1): defect {lin:.1e} against {big:.1e}; first order defect {abs(float(((e[0]-e[2])*3-(e[0]-e[1])*10).mid())):.1e}")
    # whole interval 0 < g <= G by steps [ga,gb]: e + g s/(1+g up/2) and e + g s/(1-g(N-e)/2) are increasing in g for fixed up
    def cover(G,n=2000):
        lo_x=None; rmin=None; rmax=None; r42=True
        for i in range(n):
            ga,gb=q_(G*i/n),q_(G*(i+1)/n)
            up=[(e[l]+gb*s_hi[l]/(1-gb*N/2+gb*e[l]/2)).upper() for l in range(3)]
            lo=[(e[l]+ga*s_lo[l]/(1+gb*up[l]/2)).lower() for l in range(3)]
            x=(lo[0]-up[1],up[0]-lo[1]); y=(lo[0]-up[2],up[0]-lo[2]); r42=r42 and bool(lo[1]-up[2]>0)
            if not x[0]>0: return None
            v=(float(x[0].lower()),float((y[0]/x[1]).lower()),float((y[1]/x[0]).upper()))
            lo_x=v[0] if lo_x is None else min(lo_x,v[0]); rmin=v[1] if rmin is None else min(rmin,v[1]); rmax=v[2] if rmax is None else max(rmax,v[2])
        return lo_x,rmin,rmax,r42
    for G in (Fr(1,400),Fr(1,200),Fr(1,100),Fr(1,60),Fr(1,50),Fr(1,40),Fr(1,30),Fr(1,25),Fr(1,21),Fr(1,20)):
        if G*N>=2: break
        c=cover(G); print(f"   all 0<g<={G}:", "order not decided" if c is None else f"(E2-E0)/g >= {c[0]:.6f}, ratio in [{c[1]:.4f},{c[2]:.4f}], E4>E2 {c[3]}, all other states of the sector above {bool(q_(G)*(N-e[2])<1)}")
print("RESULT done")

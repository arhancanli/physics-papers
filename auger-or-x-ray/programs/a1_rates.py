# a1: rates of the terms of 2l2l' (two electrons) and 1s2l2l' (three electrons) in the hydrogenic limit. Slater-Condon rules, 3j symbols, Coulomb functions from 1F1.
# Units: length 1/Z, energy Z^2 Hartree. w = first-order energy / lambda, GA = Auger rate, GX = X-ray rate / (alpha^3 Z^4), both in atomic units.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
from mpmath import mp, mpf, sqrt, exp, pi, quad, gamma, hyp1f1, inf, mpc, matrix, eigsy, fac, linspace
from math import factorial as F_
def wigner_3j(a,b,c,d,e,f):   # integer arguments, Racah formula
    if d+e+f!=0 or c<abs(a-b) or c>a+b or abs(d)>a or abs(e)>b or abs(f)>c: return 0.
    t=0.
    for x in range(0,a+b-c+1):
        q=[x,c-b+x+d,c-a+x-e,a+b-c-x,a-x-d,b-x+e]
        if min(q)<0: continue
        p=1
        for y in q: p*=F_(y)
        t+=(-1)**x/p
    import math
    pre=F_(a+b-c)*F_(a-b+c)*F_(-a+b+c)/F_(a+b+c+1)*F_(a+d)*F_(a-d)*F_(b+e)*F_(b-e)*F_(c+f)*F_(c-f)
    return (-1)**(a-b-f)*math.sqrt(pre)*t
import itertools, functools
mp.dps = 20
R10 = lambda r: 2*exp(-r)
R20 = lambda r: exp(-r/2)*(1-r/2)/sqrt(2)
R21 = lambda r: exp(-r/2)*r/(2*sqrt(6))
k = 1/sqrt(mpf(2))          # electron energy 1/4 = k^2/2
def Rc(l):                   # energy normalised continuum function (Hartree): R -> sqrt(2/(pi k)) sin(..)/r
    eta = -1/k
    C = 2**l*exp(-pi*eta/2)*abs(gamma(l+1+mpc(0,1)*eta))/fac(2*l+1)
    N = sqrt(2/(pi*k))
    def f(r):
        x = k*r
        return (N*C*x**(l+1)*exp(-mpc(0,1)*x)*hyp1f1(l+1-mpc(0,1)*eta, 2*l+2, 2*mpc(0,1)*x)).real/r
    return f
import numpy as np
# radial grid: Gauss-Legendre panels
def grid(rmax=60., n=16, pan=26):
    x,w = np.polynomial.legendre.leggauss(n)
    e = np.concatenate([[0],np.geomspace(0.05,rmax,pan)])
    r = np.concatenate([(b-a)/2*x+(a+b)/2 for a,b in zip(e[:-1],e[1:])]); ww = np.concatenate([(b-a)/2*w for a,b in zip(e[:-1],e[1:])])
    return r,ww
r,w = grid(n=16,pan=26)
def tab(f): return np.array([float(f(mpf(x))) for x in r])
rad = {'1s':tab(R10),'2s':tab(R20),'2p':tab(R21),'e0':tab(Rc(0)),'e1':tab(Rc(1)),'e2':tab(Rc(2))}
L = {'1s':0,'2s':0,'2p':1,'e0':0,'e1':1,'e2':2}
def Rk(K,a,b,c,d):  # int a(1)c(1) r<^K/r>^(K+1) b(2)d(2)
    f = rad[a]*rad[c]*r**2; g = rad[b]*rad[d]*r**2
    # inner integral by fine cumulative quadrature on the same panels: use matrix form with panel splitting
    return inner(K,f,g)
from numpy.polynomial import legendre as Lg
n=16
xg,wg = Lg.leggauss(n)
# integration matrix inside a panel: int_{-1}^{x_i} of the interpolant
V = Lg.legvander(xg,n-1); Vi = np.linalg.inv(V)
I = np.zeros((n,n))
for j in range(n):
    c = np.zeros(n); c[j]=1; ci = Lg.legint(c,lbnd=-1); I[:,j] = Lg.legval(xg,ci)
Im = I@Vi
edges = np.concatenate([[0],np.geomspace(0.05,60.,26)])
def cum(h):
    out = np.zeros_like(h); tot=0.
    for p in range(len(edges)-1):
        s=slice(p*n,(p+1)*n); hl=(edges[p+1]-edges[p])/2
        out[s]=tot+hl*(Im@h[s]); tot+=hl*(wg@h[s])
    return out,tot
def inner(K,f,g):
    a,_ = cum(g*r**K); b,t = cum(g*r**(-K-1))
    return float(np.sum(w*f*(a*r**(-K-1)+(t-b)*r**K)))
@functools.lru_cache(None)
def Rkc(K,a,b,c,d): return Rk(K,a,b,c,d)
@functools.lru_cache(None)
def ck(K,l,m,lp,mp_):  # c^K(lm,l'm') = sqrt(4pi/(2K+1)) <lm|Y_K,m-m'|l'm'>
    q=m-mp_
    if abs(q)>K: return 0.
    v = (-1)**m*float(wigner_3j(l,K,lp,0,0,0)*wigner_3j(l,K,lp,-m,q,mp_))*np.sqrt((2*l+1)*(2*lp+1))
    return v
# spin orbitals (name,m,s)
def two(a,b,c,d): # <ab|1/r12|cd>
    if a[2]!=c[2] or b[2]!=d[2] or a[1]+b[1]!=c[1]+d[1]: return 0.
    s=0.
    for K in range(0,5):
        A=ck(K,L[a[0]],a[1],L[c[0]],c[1]); 
        if A==0: continue
        B=ck(K,L[d[0]],d[1],L[b[0]],b[1])
        if B==0: continue
        s+=A*B*Rkc(K,a[0],b[0],c[0],d[0])
    return s
def anti(a,b,c,d): return two(a,b,c,d)-two(a,b,d,c)
def slater(D1,D2): # <D1| sum 1/r_ij |D2>, ordered tuples of spin orbitals
    A=list(D1);B=list(D2)
    ex1=[x for x in A if x not in B]; ex2=[x for x in B if x not in A]
    if len(ex1)>2: return 0.
    # sign: bring the differing orbitals to the front
    def sgn(D,ex):
        s=1; D=list(D)
        for i,x in enumerate(ex):
            j=D.index(x); 
            for t in range(j,i,-1): D[t],D[t-1]=D[t-1],D[t]; s=-s
        return s,D
    s1,DA=sgn(A,ex1); rest=DA[len(ex1):]
    s2,DB=sgn(B,ex2); restB=DB[len(ex2):]
    # permute restB into the order of rest
    s3=1; restB=list(restB)
    for i,x in enumerate(rest):
        j=restB.index(x)
        for t in range(j,i,-1): restB[t],restB[t-1]=restB[t-1],restB[t]; s3=-s3
    s=s1*s2*s3
    if len(ex1)==2: return s*anti(ex1[0],ex1[1],ex2[0],ex2[1])
    if len(ex1)==1: return s*sum(anti(ex1[0],x,ex2[0],x) for x in rest)
    return sum(anti(x,y,x,y) for x,y in itertools.combinations(rest,2))
so2=[('2s',0,s) for s in (1,-1)]+[('2p',m,s) for m in (-1,0,1) for s in (1,-1)]
so1=[('1s',0,s) for s in (1,-1)]
def dets(ncore,nL): return [c+d for c in itertools.combinations(so1,ncore) for d in itertools.combinations(so2,nL)]
def H(ds): return np.array([[slater(a,b) for b in ds] for a in ds])
def onebody_p(q,D1,D2): # <D1| sum_j x_q |D2> with x_q = r C1q; only 1s-2p used
    ex1=[x for x in D1 if x not in D2]; ex2=[x for x in D2 if x not in D1]
    if len(ex1)!=1: return 0.
    a,b=ex1[0],ex2[0]
    if a[2]!=b[2]: return 0.
    rr=float(np.sum(w*rad[a[0]]*rad[b[0]]*r**3))
    i=list(D1).index(a); j=list(D2).index(b)
    r1=[x for x in D1 if x!=a]; r2=[x for x in D2 if x!=b]
    # sign of ordering of the rest (both sorted in the same way)
    return (-1)**(i+j)*rr*(-1)**q*ck(1,L[a[0]],a[1],L[b[0]],b[1])*(1 if a[1]-b[1]==q else 0)*(-1)**q
def analyse(ncore,nL,tag):
    up=dets(ncore,nL)
    W=H(up); 
    # add tiny symmetry labels: Lz, Sz blocks
    res=[]
    labs={}
    for i,d in enumerate(up): labs.setdefault((sum(x[1] for x in d),sum(x[2] for x in d)),[]).append(i)
    fin_core=dets(ncore+1,nL-2) if nL>=2 else []
    fin_ph=dets(ncore+1,nL-1)
    out={}
    for (ml,ms),idx in sorted(labs.items()):
        if ml<0 or ms<0: continue
        e,v=np.linalg.eigh(W[np.ix_(idx,idx)])
        i=0
        while i<len(e):
            j=i
            while j<len(e) and abs(e[j]-e[i])<1e-7: j+=1
            U=v[:,i:j]
            GA=0.
            for f in fin_core:
                for l in (0,1,2):
                    for m in range(-l,l+1):
                        for s in (1,-1):
                            fd=f+(('e%d'%l,m,s),)
                            row=np.array([slater(fd,up[t]) for t in idx])
                            GA+=2*np.pi*np.sum((row@U)**2)
            GR=0.
            for f in fin_ph:
                for q in (-1,0,1):
                    row=np.array([onebody_p(q,f,up[t]) for t in idx])
                    GR+=4/3*(3/8)**3*np.sum((row@U)**2)
            out[(ml,ms,round(e[i],6))]=(j-i,GA/(j-i),GR/(j-i))
            i=j
    lev={}
    for (ml,ms,e),(d,a,b) in out.items(): lev.setdefault(e,[]).append((ml,ms,d,a,b))
    for e in sorted(lev):
        mlmax=max(x[0] for x in lev[e]); smax=max(x[1] for x in lev[e])
        x=[y for y in lev[e] if y[0]==mlmax and y[1]==max(z[1] for z in lev[e] if z[0]==mlmax)][0]
        a,b=(0. if abs(x[3])<1e-12 else x[3]),(0. if abs(x[4])<1e-12 else x[4])
        print("%s w=%.6f L=%d 2S=%d GA=%.6e GX=%.6e theta*=%s Z*=%s"%(tag,e,mlmax,smax,a,b,("%.6f"%(a/b)) if b else "none",("%.2f"%((a/b)**.25*137.036**.75)) if b else "none"))
print("2p-1s rate check (2/3)^8 =",(2/3)**8, "norms", [float(np.sum(w*rad[x]**2*r**2)) for x in('1s','2s','2p')])
analyse(0,2,"N2"); analyse(1,2,"N3")
rss(100); print("RESULT a1 done")

"""PROGRAM B, written separately from program A: explicit torus threshold for the three-body contact interaction, mpmath interval arithmetic
and exact integers. Differences: lattice sums by layer-cake integrals; the overlaps of shifted modes by Cauchy estimates; the gain sup_q by
integration of the Gamma density; the tail by an integral-free geometric bound; the wrap-around error of the squares by one Cauchy-Schwarz
over all terms of an operator F (not pair by pair).   usage: torus_b.py data/cert_mr.json.gz all|14.5|16|refuse table.txt"""
import sys,json,gzip,math
from fractions import Fraction as Fr
from mpmath import iv,mp,mpf
iv.dps=60; mp.dps=60
X=lambda q: iv.mpf(Fr(q).numerator)/Fr(q).denominator
hi=lambda x: mpf(x.b); lo=lambda x: mpf(x.a); U=lambda x: iv.mpf(x.b)
C=json.load(gzip.open(sys.argv[1],'rt')); th=X(C['theta']); fac=math.factorial
def pois_mean(x): return iv.mpf(1) if x==0 else iv.exp(x*iv.log(iv.mpf(x))-x-iv.log(iv.mpf(fac(x))))
# number of lattice points g != 0 with |g| <= rho is <= 4 rho/L + 4 rho^2/L^2, and 0 for rho < L.
# For decreasing f on [L,inf): sum_{g!=0} f(|g|) = int (-f') N <= upper Riemann-Stieltjes sum on a mesh.
def lattice_sum(f,L,rmax=6,steps=400):
    s=iv.mpf(0); h=iv.mpf(rmax-1)/steps; prev=f(L)
    for i in range(steps):
        x1=(1+h*(i+1)); nxt=f(L*x1); s+=(prev-nxt)*(4*x1+4*x1*x1); prev=nxt
    # beyond rmax*L: Gaussian tails; f(rho) <= f(rmax L) exp(-(rho/L-rmax)*80) for all f used here (checked: exponent slope >= 80 per L)
    return U(s+prev*(4*rmax+4*rmax**2+iv.mpf(8*rmax+4)/80*2+1))
def gauss_sum(c,L):
    assert lo(2*c*6*L*L)>80, 'slope'
    return lattice_sum(lambda r: iv.exp(-c*r*r),L)
def overlap(i,j,L):   # sup over s of nothing: for each s, |<e_i|t_g|e_j>| <= sqrt(i! j!) s^-(i+j) exp(s^2+2 s b-b^2/2), b=|g|/sqrt2, decreasing for b>=2s
    b=float(L.mid if hasattr(L,'mid') else mpf(L.a))/math.sqrt(2); best=None
    if i+j==0: ss=[0.0]
    else:
        s0=(-b+math.sqrt(b*b+2*(i+j)))/2; ss=[s0]
    for s in ss:
        s=iv.mpf(s); assert hi(2*s)<lo(L/iv.sqrt(2))
        pre=iv.sqrt(iv.mpf(fac(i)*fac(j)))*(s**(-(i+j)) if i+j else 1)
        v=lattice_sum(lambda r: iv.exp(s*s+2*s*r/iv.sqrt(2)-r*r/4),L); best=hi(pre*v)
        assert lo((6*L/2-iv.sqrt(2)*s)*L)>80
    return iv.mpf(best)
def lower_gamma(q,Lam):   # P(Gamma(q+1) <= Lam) >= 1 - P(Poisson(Lam) <= q); for q >= Lam: >= e^-Lam Lam^(q+1)/(q+1)! * (1 + Lam/(q+2))
    if q<Lam.a: 
        t=iv.exp(-Lam); s=t
        for k in range(1,q+1): t=t*Lam/k; s+=t
        return 1-s
    return iv.exp(-Lam+(q+1)*iv.log(Lam)-iv.log(iv.mpf(fac(q+1))))*(1+Lam/(q+2))
def make_gain(Lam):
    n=int(mpf(Lam.b)*3)+5; P=[lower_gamma(q,Lam) for q in range(n)]; lP=[iv.log(p) for p in P]; lf=[iv.log(iv.mpf(fac(q))) for q in range(n)]
    def gain(a,b):     # sup over q and over l in [a,b] (floats, enclosed)
        if b*(1+1/n)>=float(mpf(Lam.a)): return None
        m=mpf(0)
        for q in range(n):
            l=min(max(q,a),b)
            if l==0: v=iv.mpf(1 if q==0 else 0)/P[q]
            else:
                e=(q*math.log(l)-l-math.lgamma(q+1))
                if e<-60 and q<float(mpf(Lam.a)): continue      # w_q <= e^-59 and P >= 1/3: far below the maximum
                l=iv.mpf([l*(1-1e-13),l*(1+1e-13)]); v=iv.exp(q*iv.log(l)-l-lf[q]-lP[q])
            m=max(m,mpf(v.b))
        b=iv.mpf(b); t=iv.exp(Lam-b+n*iv.log(b/Lam))*(n+1)/Lam      # q >= n: decreasing in q
        return iv.mpf(max(m,mpf(t.b)))
    return gain
# ---- exact data of the operators F ----
class Term: pass
FAM=[]
for F in C['families']:
    T=[]
    for (I,J,p,e) in F['ops']:
        t=Term(); t.I,t.J,t.p=I,J,p; t.sq=Fr(math.prod(fac(x) for x in I+J)*6*3**p*fac(p),4**(C['q']+e)); T.append(t)
    FAM.append((T,[[int(x) for x in r] for r in F['rows']]))
eta=sum(X(sum(r[i]**2 for r in R)*t.sq) for T,R in FAM for i,t in enumerate(T) if len(t.J)==0)
modesI=sorted({x for T,_ in FAM for t in T for x in t.I}); a_,b_=(1,2,6,42),(0,1,6,54)
def isq(fr):          # rational upper bound of sqrt
    n=fr.numerator*fr.denominator; k=2**60; return Fr(math.isqrt(n*k*k)+1,fr.denominator*k)
AL=[[isq(t.sq) for t in T] for T,_ in FAM]
def squares_error(L,kp,km,cV):
    # Every error term: |alpha alpha'| e_mu |<c_A T_p x, c_A' T_p' x>|, A = J u (I' minus mu). e_mu <= eps_a eps_b type products are bounded by
    # e_mu <= prod over matched pairs (delta+ov) - prod delta <= 3 max over the matched pairs of ov(i,j) (ov <= 1).
    ov={}
    for i in modesI:
        for j in modesI:
            if i<=j: ov[i,j]=ov[j,i]=overlap(i,j,L)
    big=max(hi(v) for v in ov.values())
    if big>=1: return iv.mpf(10**9),iv.mpf(10**9),big      # the bound e_mu <= 3 max ov needs ov <= 1: refuse this size
    ivp=[1/pois_mean(x) for x in range(60)]; H=Z=iv.mpf(0)
    for (T,R),al in zip(FAM,AL):
        # column sums of |alpha_i||alpha_j| over the rows, exact
        idx=[i for i,t in enumerate(T) if t.I]
        if not idx: continue
        cols=[[abs(r[i]) for r in R] for i in range(len(T))]
        for i in idx:
            for j in idx:
                g=sum(map(int.__mul__,cols[i],cols[j]))
                if g==0: continue
                w=X(al[i]*al[j]*g); I,I2=T[i].I,T[j].I; mx=max((ov[x,y] for x in I for y in I2),key=hi)
                hh=zz=iv.mpf(0)
                full=len(I)*len(I2)                                       # single matchings: remaining set A = J u I' minus one element
                for y in range(len(I2)):
                    A=T[i].J+I2[:y]+I2[y+1:]; k=len(A); q=iv.mpf(1)
                    if k:
                        q=ivp[T[i].p]
                        for x in A: q=q*ivp[x]
                    hh+=len(I)*q*a_[k]*kp**k; zz+=len(I)*q*b_[k]*kp**k*cV/km**3
                if len(I)==2 and len(I2)==2:                              # two double matchings, A = J
                    A=T[i].J; k=len(A); q=iv.mpf(1)
                    if k:
                        q=ivp[T[i].p]
                        for x in A: q=q*ivp[x]
                    hh+=2*q*a_[k]*kp**k; zz+=2*q*b_[k]*kp**k*cV/km**3
                H+=U(w*3*mx*hh); Z+=U(w*3*mx*zz)
    return H,Z,big
def run(Ls):
    L=X(Ls); z1=gauss_sum(iv.mpf(1)/4,L); z=gauss_sum(iv.mpf(1)/8,L); s=gauss_sum(iv.mpf(1)/12,L); kp,km=1+z1,1-z1
    e3=2*(2*s+s*s); cV=kp**3/(1-e3)
    # sup_x sum_g exp(-|x-g|^2/2): the points within L/2 (open) of x: at most 1 closer than L/2; the rest by the count (1+2 rho/L)^2 on a mesh from L/2
    st=200; tot=iv.mpf(1); prev=iv.exp(-(L/2)**2/2); tot+=prev*4
    for i in range(st):
        x1=iv.mpf(1)/2+iv.mpf(i+1)*5/st; nx=iv.exp(-(L*x1)**2/2); tot+=(prev-nx)*((1+2*x1)**2); prev=nx
    that=U(tot+prev*300)
    Lam=3*L*L/8; gain=make_gain(Lam); u=3*L*L/16
    P17=lower_gamma(C['cap6'],u) if C['cap6']<u.a else None
    th1=1-(1-th)/P17
    def g(a,b):
        v=gain(a,b) if GAIN else None; return cV if v is None or hi(v)>hi(cV) else v
    cH,c6=[U(eta)],[iv.mpf(0)]; names=['eta']
    def add(n,x,y): cH.append(U(x)); c6.append(U(iv.mpf(0)+y)); names.append(n)
    h=c=iv.mpf(0)
    for D,v in C['a4'].items(): q=X(v)*4/3/pois_mean(int(D)); h+=q*2*kp; c+=q*kp*cV/km**3
    add('a4',h,c); h=c=iv.mpf(0)
    for D,v in C['a5'].items(): q=X(v)*5/3/pois_mean(int(D)); h+=q*kp**2; c+=q*2*kp**2/km**3*g(2.5*int(D),2.5*int(D))
    add('a5',h,c)
    h=c=iv.mpf(0); D=C['cap5']+2                                          # tail: 1/vp_{D+2} <= (1+2/D) 1/vp_D, factor 4/9: ratio < 1/2 for D >= 25
    for i in range(60):
        q5=5*(iv.mpf(2)/3)**D/pois_mean(D); q4=4*iv.mpf(3)**(-D)/pois_mean(D); h+=q5*kp**2+q4*2*kp; c+=(q5*2*kp**2+q4*kp)*cV/km**3; D+=2
    h+=q5*kp**2+q4*2*kp; c+=(q5*2*kp**2+q4*kp)*cV/km**3; add('tail',h,c)
    for n,key,lam in ((5,'e5',Fr(33,50)),(6,'e6',Fr(61,100))):
        k=n-3; h=c=iv.mpf(0)
        for D,v in C[key].items():
            D=int(D); q=X(Fr(v)/lam)*n*math.comb(D+k-1,k-1)/(3*fac(k))/pois_mean(D); N=160; m=iv.mpf(0)
            for j in range(N):                                            # weight (k-1)(1-u)^(k-2) on [0,1]; cells of equal length, exact cell weights
                w=Fr(1,N) if k==2 else Fr((N-j)**2-(N-j-1)**2,N*N); m+=X(w)*g(4.0*D*j/N,4.0*D*(j+1)/N)
            h+=q*a_[k]*kp**k; c+=q*b_[k]*kp**k/km**3*m
        add(key,h,c)
    add('E4',18*kp*z,3*z*that/km**2); add('E3',e3,0)
    eh,ez,big=squares_error(L,kp,km,cV); add('EK',eh,ez)
    H=sum(cH[1:],cH[0]); Z=sum(c6[1:],c6[0]); ok=hi(H)<1 and hi(Z)<lo(th1)
    if hi(H)<100: print('VALUE L=%s c_H<=%.6f c_6<=%.6f theta_1>=%.6f'%(Ls,math.ceil(float(hi(H))*1e6)/1e6,math.ceil(float(hi(Z))*1e6)/1e6,math.floor(float(lo(th1))*1e6)/1e6))
    print('L=%s zeta1<=%s zeta<=%s e3<=%s ov<=%s theta1>=%s'%(Ls,*(mp.nstr(hi(v),3) for v in (z1,z,e3)),mp.nstr(big,3),mp.nstr(lo(th1),12)))
    print('  parts (H,C6):',' '.join('%s=(%s,%s)'%(n,mp.nstr(hi(a),5),mp.nstr(hi(b),3)) for n,a,b in zip(names,cH,c6)))
    print('  c_H<=%s c_6<=%s g>=%s %s'%(mp.nstr(hi(H),12),mp.nstr(hi(Z),9),mp.nstr(lo(1-H),11),'OK' if ok else 'NO'),flush=True)
    return ok,1-H
GAIN=True
above=lambda x,g: lo(x)>hi(X(g))
bad=0
def chk(name,good):
    global bad; bad+=(not good); print('CHECK %s %s'%('PASS' if good else 'FAIL',name),flush=True)
mode=sys.argv[2]; tab=[l.split()[1:3] for l in open(sys.argv[3]) if l.startswith('torus')]
if mode=='refuse':
    chk('shortest period 13 is refused',not run('13')[0]); GAIN=False; chk('period 16 without the average over directions is refused',not run('16')[0])
else:
    for L,g in tab:
        if mode not in ('all',L): continue
        ok,glo=run(L); up1=Fr(g)+Fr(1,10**len(g.split('.')[1]))
        chk('shortest period >= %s: gap >= %s'%(L,g),ok and above(glo,g)); chk('the constant %.5g is refused at this period'%float(up1),not above(glo,up1))
print('RESULT torus B '+('PASS' if bad==0 else 'FAIL'))

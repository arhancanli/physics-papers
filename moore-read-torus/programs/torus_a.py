"""PROGRAM A. Explicit torus threshold for the three-body contact interaction (Moore-Read), ball arithmetic (python-flint).
Input: the planar certificate cert_mr.json.gz; (F1) is checked by planar_a.py and planar_b.py. Units: magnetic length 1, B = 1.
For a torus whose shortest period is >= L:   H_T^2 >= (1-c_H) H_T + (theta1 - c_6) C_6T   with c_H, c_6, theta1 computed here (upper, upper, lower bounds).
usage: torus_a.py data/cert_mr.json.gz all|14.5|16|refuse table.txt"""
import sys,json,gzip,math
from itertools import permutations,combinations
from fractions import Fraction as Fr
from flint import arb,fmpz_mat,fmpq,ctx
ctx.prec=256
cert=json.load(gzip.open(sys.argv[1],'rt')); f=math.factorial
A=lambda x: arb(fmpq(Fr(x).numerator,Fr(x).denominator)); up=lambda x: arb(x.upper()); fl=lambda x: float(x.upper())
theta=A(cert['theta']); D0=cert['cap5']; D6=cert['cap6']; assert D0%2==1
a4={int(k):A(v) for k,v in cert['a4'].items()}; a5={int(k):A(v) for k,v in cert['a5'].items()}
d5={int(k):A(Fr(v)/Fr(33,50)) for k,v in cert['e5'].items()}; d6={int(k):A(Fr(v)/Fr(61,100)) for k,v in cert['e6'].items()}
vp=lambda x: arb(1) if x==0 else (arb(x)**x)*(-arb(x)).exp()/f(x)      # Poisson weight at its mean
PR={1:(2,1),2:(6,6),3:(42,54)}                                          # density prices (a_k,b_k)
pn=lambda n,D: arb(n)/3*math.comb(D+n-4,n-4)/(f(n-3)*vp(D))             # price of one block
# ---- lattice sums: at most (1+2 rho/L)^2 lattice points in a closed disc of radius rho ----
def S(c,L):            # sum_{g != 0} exp(-c|g|^2)
    s=arb(0)
    for j in range(80):
        t=(-c*(1+arb(j)/4)**2*L*L).exp()*(1+2*(1+arb(j+1)/4))**2; s+=t
    return s+t         # the ratio of consecutive terms is < 1/2 there
def theta_hat(L):      # sup_x sum_g exp(-|x-g|^2/2)
    s=arb(0)
    for j in range(80):
        t=(-(arb(j)*L/4)**2/2).exp()*(1+arb(j+1)/2)**2; s+=t
    return s+t
def eps_table(L,mmax): # |<Per t_R e_i, Per t_R e_j> - delta_ij| <= sum_{g != 0} |<e_i|t_g|e_j>|, beta^2 = |g|^2/2
    E={}
    for i in range(mmax+1):
        for j in range(i,mmax+1):
            s=arb(0)
            for h in range(80):
                lo=(1+arb(h)/4)*L/arb(2).sqrt(); hi=(1+arb(h+1)/4)*L/arb(2).sqrt()
                pol=sum((hi**(i+j-2*k)/(f(k)*f(i-k)*f(j-k)) for k in range(i+1)),arb(0))*(arb(f(i))*f(j)).sqrt()
                t=(-lo*lo/2).exp()*pol*(1+2*(1+arb(h+1)/4))**2; s+=t
            E[i,j]=E[j,i]=up(s+t)
    return E
def gain_factory(Lam): # M(l0,l1) >= sup_{q, l in [l0,l1]} w_q(l)/P(Poisson(Lam) >= q+1)
    Q=int(3*float(Lam)); P=[]; c=arb(0); w=(-Lam).exp()
    for q in range(Q+1):
        c+=w; wn=w*Lam/(q+1)          # w = w_q(Lam), wn = w_{q+1}(Lam)
        P.append(1-c if q<float(Lam) else wn); w=wn
    lf=[arb(f(q)) for q in range(Q+1)]
    def M(l0,l1):
        if not l1*(1+arb(1)/(Q+1))<Lam: return None
        best=0.0; l0f,l1f=float(l0),float(l1)
        for q in range(Q+1):
            l=l0 if q<l0f else (l1 if q>l1f else arb(q))
            v=(l**q)*(-l).exp()/lf[q]/P[q]; assert v.is_finite(); best=max(best,float(v.upper()))
        h=(Lam-l1).exp()*(l1/Lam)**(Q+1)*(Q+2)/Lam
        return arb(max(best,float(h.upper()))*(1+1e-12))
    return M
# ---- certificate ----
fam=[]
for F in cert['families']:
    ops=F['ops']; sc=[]
    for (I,J,p,e) in ops:
        n=math.prod(map(f,I))*math.prod(map(f,J))*6*3**p*f(p); sc.append(arb(n).sqrt()*arb(2)**(-cert['q']-e))
    R=fmpz_mat([[abs(int(x)) for x in r] for r in F['rows']]); G=R.transpose()*R
    fam.append(([(tuple(I),tuple(J),p) for I,J,p,e in ops],sc,G))
    assert len(set(fam[-1][0]))==len(ops)
eta=sum((sc[i]**2*arb(G[i,i]) for ops,sc,G in fam for i,(I,J,p) in enumerate(ops) if not J),arb(0))
mI=max(max(I+(0,)) for ops,_,_ in fam for I,J,p in ops)
nmu={}
def run(L,verbose=True,gain=True):
    z1=up(S(arb(1)/4,L)); z=up(S(arb(1)/8,L)); s12=up(S(arb(1)/12,L)); th=up(theta_hat(L)); kp=1+z1; km=1-z1
    e3=2*((1+s12)**2-1); cV=kp**3/(1-e3)
    r=L/2; Lam=3*r*r/2; M=gain_factory(Lam)
    u=3*r*r/4; rho=1-sum(((-u).exp()*u**j/f(j) for j in range(D6+1)),arb(0)); th1=1-(1-theta)/rho
    g=lambda l0,l1: (lambda m: cV if m is None or float(m)>float(cV) else m)(M(l0,l1) if gain else None)
    cH=eta; c6=arb(0); part={'eta':fl(eta)}
    def add(name,h,c):
        nonlocal cH,c6; cH=cH+up(h); c6=c6+up(c); part[name]=(fl(h),fl(c))
    k1=(2*kp,kp/km**3); k2=(kp**2,2*kp**2/km**3)
    x=[a*arb(4)/3/vp(D) for D,a in a4.items()]; add('a4',sum(x,arb(0))*k1[0],sum(x,arb(0))*k1[1]*cV)
    add('a5',sum((a*arb(5)/3/vp(D) for D,a in a5.items()),arb(0))*k2[0],sum((a*arb(5)/3/vp(D)*g(arb(5*D)/2,arb(5*D)/2) for D,a in a5.items()),arb(0))*k2[1])
    # tail D > D0, odd, no gain: ratio of consecutive odd terms < 1/2
    t4=t5=arb(0)
    for D in range(D0+2,D0+122,2):
        y4=3*(arb(1)/3)**D*4/3/vp(D); y5=3*(arb(2)/3)**D*5/3/vp(D); t4+=y4; t5+=y5
    t4+=y4; t5+=y5; add('tail',t4*k1[0]+t5*k2[0],(t4*k1[1]+t5*k2[1])*cV)
    for n,dd in ((5,d5),(6,d6)):
        k=n-3; h=c=arb(0); ak,bk=PR[k]
        for D,d in dd.items():
            m=arb(0)
            for j in range(100):
                u0,u1=arb(j)/100,arb(j+1)/100; w=(u1-u0) if k==2 else (1-u0)**2-(1-u1)**2; m+=w*g(4*D*u0,4*D*u1)
            h+=d*pn(n,D)*ak; c+=d*pn(n,D)*bk*m
        add('d%d'%n,h*kp**k,c*kp**k/km**3)
    add('E4',18*kp*z,3*z*th/km**2); add('E3',e3,arb(0))
    # error of the squares: contractions that wind around the torus
    E=eps_table(L,mI); pr={0:(arb(1),arb(0))}
    for k in (1,2,3): pr[k]=(kp**k*PR[k][0],kp**k*PR[k][1]*cV/km**3)
    vi=[1/vp(q) for q in range(60)]; eh=ec=arb(0); S1=arb(0)
    for ops,sc,G in fam:
        for i,(I,J,p) in enumerate(ops):
            if not I: continue
            for j,(I2,J2,p2) in enumerate(ops):
                if not I2: continue
                hh=cc=arb(0); s1=arb(0)
                for m in range(1,min(len(I),len(I2))+1):
                    for a in combinations(range(len(I)),m):
                        for b in permutations(range(len(I2)),m):
                            es=[E[I[x],I2[y]] for x,y in zip(a,b)]; e=es[0] if m==1 else es[0]+es[1]+es[0]*es[1]
                            Aset=list(J)+[I2[y] for y in range(len(I2)) if y not in b]; k=len(Aset)
                            w=arb(1) if k==0 else vi[p]*math.prod((vi[q] for q in Aset),start=arb(1))
                            hh+=e*w*pr[k][0]; cc+=e*w*pr[k][1]
                co=sc[i]*sc[j]*arb(G[i,j]); eh+=co*hh; ec+=co*cc
    add('EK',eh,ec)
    if verbose: print('VALUE L=%s c_H<=%.6f c_6<=%.6f theta_1>=%.6f'%(L.str(6,radius=False),math.ceil(fl(cH)*1e6)/1e6,math.ceil(fl(c6)*1e6)/1e6,math.floor(float(th1.lower())*1e6)/1e6))
    ok=bool(cH<1) and bool(c6<th1)
    glo=1-cH
    if verbose:
        print('L=%s zeta1<=%.2e zeta<=%.2e e3<=%.2e cV-1<=%.2e eps(max mode %d)<=%.2e theta1>=%.12f'%(L.str(6,radius=False),fl(z1),fl(z),fl(e3),fl(cV-1),mI,fl(E[mI,mI]),float(th1.lower())))
        print('  parts (H, C6):',' '.join('%s=%s'%(k,('%.7g'%v if isinstance(v,float) else '(%.3g, %.3g)'%v)) for k,v in part.items()))
        print('  c_H<=%.12f  c_6<=%.10f  g>=%.12f  %s'%(fl(cH),fl(c6),float(glo.lower()),'OK' if ok else 'NO'),flush=True)
    
    return ok,glo
above=lambda x,g: bool(x>A(g))
bad=0
def chk(name,good):
    global bad; bad+=(not good); print('CHECK %s %s'%('PASS' if good else 'FAIL',name),flush=True)
mode=sys.argv[2]; tab=[l.split()[1:3] for l in open(sys.argv[3]) if l.startswith('torus')]
if mode=='refuse':
    chk('shortest period 13 is refused',not run(A('13'))[0]); chk('period 16 without the average over directions is refused',not run(A('16'),gain=False)[0])
else:
    for L,g in tab:
        if mode not in ('all',L): continue
        ok,glo=run(A(L)); up1=Fr(g)+Fr(1,10**len(g.split('.')[1]))
        chk('shortest period >= %s: gap >= %s'%(L,g),ok and above(glo,g)); chk('the constant %.5g is refused at this period'%float(up1),not above(glo,up1))
print('RESULT torus A '+('PASS' if bad==0 else 'FAIL'))

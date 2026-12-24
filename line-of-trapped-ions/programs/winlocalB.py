# Program B for the window inequality (W) inside the cube |d-1|<=G=2^-15 (ball arithmetic, python-flint).  usage: python winlocalB.py CERTFILE
# d=1+g*b with |b|_inf=1, 0<g<=G; rho=g^(1/2)*y. Divided by g^2 the inequality (W) becomes  Q(b)+g*(cubic remainder)>=0, see the paper, Section "The window inequality".
# For multipliers c/(2j^3)(1+g*om) every pair contributes c/j*(X^2-k*min(0,A)^2)-g*Rem, X=b_pq/j, A=om+l*X.
import sys, itertools, time
from flint import arb, ctx, fmpq
import numpy as np
ctx.prec=80
L=[l.split() for l in open(sys.argv[1]) if l.strip()]
q=lambda s: arb(fmpq(int(round(float(s)*10**6)),10**6))
c=[[q(x) for x in r] for r in L[:6]]; Nm=[[q(x) for x in r] for r in L[6:11]]; T1=[[q(x) for x in r] for r in L[11:16]]; T2=[[q(x) for x in r] for r in L[16:20]]
t0=arb(fmpq(1,1000)); kap=arb(fmpq(19,10000)); vB=arb(fmpq(1,100)); G=arb(fmpq(1,2**15)); m,n=6,5
P=[(p,r) for p in range(m) for r in range(p+1,m)]
def pd(M):
    k_=len(M); M=[r[:] for r in M]
    for k in range(k_):
        if not M[k][k]>0: return False
        for i in range(k+1,k_):
            f=M[i][k]/M[k][k]
            for j in range(k+1,k_): M[i][j]-=f*M[k][j]
    return True
Et=[[Nm[a][b]-(vB if a==b else 0) for b in range(n)] for a in range(n)]; ok=pd(Et)   # positive: so the condition at g=G implies it for smaller g
B0=[[arb(0)]*m for _ in range(m)]
for a in range(n):
    for b in range(n):
        for x in (0,1):
            for y in (0,1): B0[a+x][b+y]+=Et[a][b]/G
# the neighbour terms are convex in s for r^2<=(1+G)^2+2: 2 kap r^5<=(3/4)c
ok=ok and all(bool(2*kap*((1+G)**2+2)**2*((1+G)**2+2).sqrt()<c[p][p+1]*3/4) for p in range(n))
C=np.array([[float(x) for x in r] for r in L[:6]]); T=np.array([[float(x) for x in r] for r in L[11:16]]); gf=2.0**-15; kf=.0019; Bf=np.array([[float(x.mid()) for x in r] for r in B0])
def witness(b):      # floating point: minimise y.B0.y + sum of the quadratic pair terms over y in R^6; returns the numbers om
    x=np.r_[0,np.cumsum(b)]; H0=2*Bf; amp=0
    lin=np.array([T[p,4]*max(0,-b[p]) for p in range(n)])
    la=lambda p,r,s: C[p,r]/(r-p)**3*(1.5*(x[r]-x[p])/(r-p)+.75*s/(r-p)**2)+((-2*kf*s+lin[p]) if r==p+1 else 0)
    y=np.array([(-1.)**i for i in range(m)])*.4
    for it in range(40):
        g=H0@y; H=H0.copy()
        for p,r in P:
            z=y[p]-y[r]; l=la(p,r,z*z); k=.75*C[p,r]/(r-p)**5-(2*kf if r==p+1 else 0); g[p]+=2*l*z; g[r]-=2*l*z; h=2*l+4*k*z*z; H[p,p]+=h; H[r,r]+=h; H[p,r]-=h; H[r,p]-=h
        w=np.linalg.eigvalsh(H)[0]
        if w<1e-3: H+=np.eye(m)*(1e-3-w+.01)
        s=np.linalg.solve(H,-g); s*=min(1,.3/np.abs(s).max()); y=y+s
        if np.abs(s).max()<1e-12: break
    l={(p,r):-la(p,r,(y[p]-y[r])**2) for p,r in P}; M=Bf.copy()
    for (p,r),v in l.items(): M[p,p]-=v; M[r,r]-=v; M[p,r]+=v; M[r,p]+=v
    e=np.linalg.eigvalsh(M)[0]; eps=max(0,1e-7-e)      # room for strict positivity: the forms of the neighbours on (1,-1,...) add up to 20
    return {(p,r):2*(r-p)**3/C[p,r]*(v-(eps*.31 if r==p+1 else 0)) for (p,r),v in l.items()}
mag=lambda z: arb(abs(z).upper())
def neg(z): return z if z<0 else (arb(0) if z>=0 else -arb(0).union(mag(z)))
def test(b0,h0):
    om=witness(b0); M=[r[:] for r in B0]
    for (p,r),w in om.items():
        z=c[p][r]/(2*(r-p)**3)*arb(w); M[p][p]-=z; M[r][r]-=z; M[p][r]+=z; M[r][p]+=z
    if not pd(M): return False
    V=arb(0); loss=arb(0); Rem=arb(0); g=[arb(0)]*n; bb=[arb(x) for x in b0]; hh=[arb(x) for x in h0]
    for p,r in P:
        j=r-p; cc=c[p][r]; X=sum(bb[p:r],arb(0))/j; H=sum(hh[p:r],arb(0))/j; w=arb(om[p,r]); l=arb(3); k=arb(1)/6; T5=arb(0); W=mag(w); Xm=mag(X)+H
        if j==1:
            k=1/(16*(arb(3)/8-kap/cc))
            if b0[p]<0: l=3-2*T1[p][4]/cc; T5=mag(T1[p][5]); W+=mag(2*T1[p][4]/cc)*Xm
        A=neg(w+l*X); V+=cc/j*(X*X-k*A*A); d=cc/(j*j)*2*(X-k*l*A)
        for z in range(p,r): g[z]+=d
        cu=1-k*l*l
        if not cu>=0: loss+=cc/j*mag(cu)*H*H
        if not G*(Xm+W)<arb(fmpq(1,50)): return False
        if j>1: Rem+=cc/j*(arb('0.12')*W**3+W*Xm**2/2+arb('1.03')*Xm**3+10*G*Xm**4)
        else:
            Sg=(W+3*Xm+1)/(arb(3)/2-4*kap/cc); y=2*Xm+Sg+G*Xm*Xm      # the minimiser s of the exact pair term is below g*Sg
            if not (y<20 and G*(y+W)<arb(fmpq(1,50))): return False
            Rem+=cc*(arb(3)/4*(2*Xm+Sg)*Xm**2+arb('0.34')*y**3)+T5*Xm**2*Sg*(1+4*k)
    for p in range(n):
        a=(T1[p][0] if b0[p]<0 else T1[p][3])-t0; V+=a*bb[p]*bb[p]; g[p]+=2*a*bb[p]
        if not a>=0: loss+=mag(a)*hh[p]**2
        Rem+=mag(T1[p][1])+mag(T1[p][2]) if b0[p]<0 else mag(a)
    for p in range(n-1):
        z=-(bb[p]+bb[p+1])/2; e=z if z>0 else arb(0); a=T2[p][0]; H=(hh[p]+hh[p+1])/2; V+=a*e*e; g[p]-=a*e; g[p+1]-=a*e
        if not a>=0: loss+=mag(a)*H*H
        Rem+=mag(T2[p][1])
    return bool(V-loss-G*Rem-sum((mag(x)*y for x,y in zip(g,hh)),arb(0))>0)
st=[]; t=time.time()
for f in range(n):
    for sg in (-1.,1.):
        for z in itertools.product((-.5,.5),repeat=n-1):
            b=list(z[:f])+[sg]+list(z[f:]); h=[.5]*n; h[f]=0.; st.append((b,h))
faces=len(st); share=fmpq(0); nodes=leaves=mir=0; fail=False
def vol(h):
    v=fmpq(1)
    for x in h:
        if x: v*=fmpq(int(x*2**40),2**39)
    return v
while st:
    b,h=st.pop(); nodes+=1
    if b[0]+h[0]<b[-1]-h[-1]: mir+=1; share+=vol(h); continue
    if test(np.array(b),h): leaves+=1; share+=vol(h); continue
    k=max(range(n),key=lambda i:h[i]*(1+.01*i))
    if h[k]<1e-3: fail=True; print('FAIL',b,h); break
    for s in (-1,1):
        b2=list(b); h2=list(h); h2[k]/=2; b2[k]+=s*h2[k]; st.append((b2,h2))
print('RESULT winlocalB nodes=%d certified=%d mirror=%d share=%s of %d time=%.0fs %s'%(nodes,leaves,mir,share,faces,time.time()-t,'PASS' if ok and not fail and share==faces else 'FAIL'))

# Certificate check, program 1.  usage: check_kernel_1.py kernels/kernel_dX.txt [factor]
# Reads (P,Q), computes the potential of two gates in ball arithmetic (python-flint, 200 bits), forms v_M, mu*, A, B, R of Section 8.3 and
# verifies v_M^ - lambda |b|^2 >= 0 on the whole torus: values, gradients and Hessians on a 2048 x 2048 grid by FFT (double precision, safety term
# 1e-10) and an explicit bound for the third derivatives.  factor: lambda = factor * (value of v_M^/|b|^2 at the M point); default 0.995.
import sys, math, numpy as np
from flint import arb, ctx
ctx.prec=200
L=open(sys.argv[1]).read().split("\n"); h=L[0].split(); FACTOR=float(sys.argv[2]) if len(sys.argv)>2 else 0.995; N,HH=1024,2
d,m,R0,den,nP,nQ=float(h[0]),*map(int,h[1:]); ROWS=[tuple(map(int,l.split())) for l in L[1:1+nP+nQ]]
CLAIM={1:0.07862,1.5:0.05728,2:0.04875,3:0.04155,4:0.03822,5:0.03616}          # the values cbar/V of Table 2
DD=arb(repr(d)) if d!=int(d) else arb(int(d))
gd=lambda i,j:max(abs(i),abs(j),abs(i+j)); A3=[(0,0),(1,0),(0,1)]
def Vb(s2):    # V(r)=(2/d) sum_{n odd} K0(n pi r/2d); remainder < last term/(1-e^{-pi r/d})
    r=arb(s2).sqrt(); x=arb.pi()*r/(2*DD); t=arb(0); n=1
    while True:
        k=(x*n).bessel_k(0); t+=k
        if k.upper()<arb(2)**-150: break
        n+=2
    t+=arb(0,(k*4/(1-(-2*x).exp())).upper()); return t*2/DD
R1=R0+int(14*d)+10; V1=Vb(1); cache={}
def v(s):
    q=s[0]**2+s[0]*s[1]+s[1]**2
    if q not in cache: cache[q]=Vb(q)/V1
    return cache[q]
def orbit(p,q2):   # all images under the point group; q2=True: displacement z-(2/3)(1,1), only 120-degree rotations
    x=(3*p[0]-2,3*p[1]-2) if q2 else (3*p[0],3*p[1]); o=set()
    for k in range(6):
        if not q2 or k%2==0:
            for y in (x,(x[1],x[0])): o.add(((y[0]+2)//3,(y[1]+2)//3) if q2 else (y[0]//3,y[1]//3))
        x=(-x[1],x[0]+x[1])
    return o
P={}; Q={}
for i,j,c in ROWS[:nP]:
    for o in orbit((i,j),False): assert P.get(o,c)==c; P[o]=c
for i,j,c in ROWS[nP:]:
    for o in orbit((i,j),True): assert Q.get(o,c)==c; Q[o]=c
# v_M = 1/2 B* M B, integers over 2*den
vM={}
for r,c in P.items():
    for a in A3:
        for b in A3: s=(r[0]-a[0]+b[0],r[1]-a[1]+b[1]); vM[s]=vM.get(s,0)+2*c
for z,c in Q.items():
    for a in A3:
        for b in A3:
            s=(z[0]-a[0]-b[0],z[1]-a[1]-b[1])
            for t in (s,(-s[0],-s[1])): vM[t]=vM.get(t,0)+c
vM={s:c for s,c in vM.items() if c}
def w12(R):        # one twelfth representatives with multiplicity, 1<=norm<=R
    for g in range(1,R+1):
        for i in range(g+1):       # s=(g-i,i), all six sides
            j=g-i
            if i<=j: yield (j,i),(6 if i==0 or i==j else 12)
chi2=lambda s:2 if (s[0]-s[1])%3==0 else -1
v0=arb(0); resid=arb(0); far=arb(0); far2=arb(0); mu=arb(0)
seen=0
for s,k in w12(R1):
    g=gd(*s); vs=v(s); v0-=vs*k*chi2(s)/2; mu+=vs*k
    x=vs-arb(vM.get(s,0))/(2*den) if g<=R0+2 else vs
    if g<=R0+2: seen+=k if s in vM else 0
    a=abs(x); resid+=a*k*(g+1); far2+=a*k*(s[0]**2+s[0]*s[1]+s[1]**2)
assert seen==len(vM)-((0,0) in vM)
qr=(-arb.pi()/(2*DD)*arb(3).sqrt()/2).exp()      # beyond R1: V(s)<=V(g sqrt3/2)<= V1' q^(g-1), 6g sites of norm g
rest=sum((qr**(g-1)*Vb(1)/V1*0+Vb(arb(3)/4*R1*R1)/V1*qr**(g-R1))*6*g*(g+1)*(g*g+1) for g in range(R1+1,R1+int(60*d)+200))
rest=rest*2
v0+=arb(0,rest.upper()); x0=abs(v0-arb(vM.get((0,0),0))/(2*den))
Tail=(resid+rest+x0)*arb(15)/4; eps2=(far2+rest)/4/arb("0.2"); mustar=(mu-v0/2)/3
# A and B
duu=lambda r:min(gd(r[0]+a[0]-b[0],r[1]+a[1]-b[1]) for a in A3 for b in A3)
dud=lambda z:min(gd(z[0]-a[0]-b[0],z[1]-a[1]-b[1]) for a in A3 for b in A3)
p1=p2=Bs=0
for f,D in ((P,duu),(Q,dud)):
    for r,c in f.items():
        g=D(r)
        if g>m: p1+=2*c if c>0 else -c; p2+=c if c>0 else -2*c
        Bs+=abs(c)*(max(g-2*m-1,0)+max(g-2*m+1,0))
A=arb(max(p1,p2))/(2*den); B=3*arb(Bs)/den
# C1 (lambda in the paper): value of v_M^/|b|^2 at the M point times FACTOR, then positivity
ex=sum(((-1)**s[0]*2-chi2(s))*c for s,c in vM.items())/(4*den); C1=math.floor(ex*FACTOR*1e6)/1e6; c1=C1+float(eps2.upper())+1e-9
# the (H N)^2 grid is done as H^2 shifted N^2 grids (small memory)
cart=lambda i,j:(i+j/2,j*math.sqrt(3)/2)
G=dict((s,c/(2*den)) for s,c in vM.items())
for s,c in (((0,0),3),)+tuple((s,1) for s in((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))): G[s]=G.get(s,0)-c1*c
r2=lambda s:s[0]**2+s[0]*s[1]+s[1]**2
dl=4*math.pi/3/N/HH
Gs=np.array(list(G)); Gc=np.array([G[tuple(s)] for s in Gs]); Ps=np.array(list(P)); Pc=np.array([P[tuple(s)]/den for s in Ps]); Qs=np.array(list(Q)); Qc=np.array([Q[tuple(s)]/den for s in Qs])
def xy(a,q=0.0): i=a[:,0]-q; j=a[:,1]-q; return i+j/2,j*math.sqrt(3)/2
gX,gY=xy(Gs); pX,pY=xy(Ps); qX,qY=xy(Qs,2/3)
T3=(abs(Gc)*(gX**2+gY**2)**1.5).sum(); H2=(abs(Pc)*(pX**2+pY**2)).sum()+(abs(Qc)*(qX**2+qY**2)).sum()
def grid(a,c,sh):
    z=np.zeros((N,N),np.complex128); ph=c*np.exp(2j*np.pi*(a[:,0]*sh[0]+a[:,1]*sh[1])/(N*HH)); np.add.at(z,(a[:,0]%N,a[:,1]%N),ph); return np.fft.ifft2(z)*N*N
n1=n2=nf=0; minb=9.0
Kp=[(4*math.pi/3*math.cos(a*math.pi/3),4*math.pi/3*math.sin(a*math.pi/3)) for a in range(6)]
for sa in range(HH):
  for sb in range(HH):
    sh=(sa,sb); re=lambda a,c: grid(a,c,sh).real.copy(); im=lambda a,c: grid(a,c,sh).imag.copy(); ab=lambda a,c: np.abs(grid(a,c,sh))
    low=re(Gs,Gc)-T3*dl**3/6-1e-10; low-=np.hypot(im(Gs,Gc*gX),im(Gs,Gc*gY))*dl
    low-=(np.abs(re(Gs,Gc*(gX**2+gY**2)))+np.hypot(re(Gs,Gc*(gX**2-gY**2)),re(Gs,2*Gc*gX*gY)))*dl*dl/4; ok2=low>0
    low=re(Ps,Pc)-ab(Qs,Qc)-H2*dl*dl/2-c1-1e-10
    low-=(np.hypot(im(Ps,Pc*pX),im(Ps,Pc*pY))+np.hypot(ab(Qs,Qc*qX),ab(Qs,Qc*qY)))*dl; ok1=low>0; del low
    n1+=int(ok1.sum()); n2+=int((ok2&~ok1).sum()); nf+=int((~(ok1|ok2)).sum())
    if sa==sb==0:
        k=np.arange(N)*2*np.pi/N; b2=abs(1+np.exp(1j*k)[:,None]+np.exp(1j*k)[None,:])**2; kx,ky=k[:,None],(2*k[None,:]-k[:,None])/math.sqrt(3); qd=np.full((N,N),1e9)
        for p in Kp:
            for i in range(-1,3):
                for j in range(-1,3): qd=np.minimum(qd,(kx-p[0]-2*math.pi*i)**2+(ky-p[1]-2*math.pi*(2*j-i)/math.sqrt(3))**2)
        minb=(b2[qd>1e-9]/qd[qd>1e-9]).min(); del b2,qd
net=arb(C1)/4-A-B-Tail; c=float(net.lower())
s=m+2; ku=s*s+16*s/3-1; kR=4*(m+1)+32/3; kap=6+2*math.sqrt(kR/2)-.5+2*math.sqrt(3*ku/11)-3/11; t0=c/(kap+math.sqrt(18)-2)
print("d/a=%g m=%d mu*/V=%s V(sqrt3)/V=%s V(2)/V=%s V(1)a=%s"%(d,m,mustar.str(7,radius=False),(Vb(3)/V1).str(4,radius=False),(Vb(4)/V1).str(4,radius=False),V1.str(4,radius=False)))
print("  lambda/V=%.6f A=%.6f B=%.6f R=%.1e cbar/V=%.6f kappa=%.4f threshold t/V=1/%.1f"%(C1,float(A.upper()),float(B.upper()),float(Tail.upper()),c,kap,1/t0))
print("  positivity: %d cells, %d not certified; min |b|^2/q^2 on the grid %.3f"%((N*HH)**2,nf,minb))
ok=nf==0 and c>=CLAIM[d]; print("RESULT d/a=%g %s (claimed cbar/V=%.5f)"%(d,"ACCEPTED" if ok else "REFUSED",CLAIM[d])); sys.exit(0 if ok else 1)

# Numbers of Section 8, program 2: same table without quadrature (antiderivative in closed form, only the module math), search by golden section
# in w and eta, own table of inputs. Then Proposition 2.3 against the exact error of the cut-off ground state on a grid for a scalar matter energy (numpy, scipy).
# Reads the line TABLE of n1_numbers.py (first argument: path of its log) and compares every entry. A few seconds, below 100 MB.
import math, sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
pi=math.pi; bad=0
def prim(x,p,q):       # integral of sqrt((y-p)^2-q^2) from p+q to x
    y=x-p; return .5*(y*math.sqrt(y*y-q*q)-q*q*math.acosh(y/q)) if y>q else 0.
def logeps(u,th,k,r,b,w,eta,full=False):
    z=.568*((r+th/2/k)/u)**.5+b; p=th*pi/2; q=math.sqrt(p*p+z); x=pi-w
    if x<=p+q: return 1e9
    g=(x-p)**2-q*q; N=z+(pi*th/2)**2; F=(2*(1-eta)*u)**.5*prim(x,p,q)
    if N/(eta*g)*math.exp(-2*F)>.5: return 1e9
    return math.log(8**.5/u*((2*u*N)**.5*(1+((1-eta)/eta)**.5)/w+(N/(eta*g))**.5/w/w))-F
def gold(f,a,b):
    c=(5**.5-1)/2; x,y=b-c*(b-a),a+c*(b-a); fx,fy=f(x),f(y)
    for _ in range(60):
        if fx<fy: b,y,fy=y,x,fx; x=b-c*(b-a); fx=f(x)
        else: a,x,fx=x,y,fy; y=a+c*(b-a); fy=f(y)
    return min(fx,fy),(a+b)/2
def best(u,th,k,r,b):
    top=1e9
    for i in range(1,40):       # logarithmic grid in w, golden section in log eta
        w=pi*10**(-i/12); v,_=gold(lambda e:logeps(u,th,k,r,b,w,math.exp(e)),-9.,-.02); top=min(top,v)
    return top
rows=[]; Phi0=2.067833848e-15; h=6.62607015e-34; e=1.602176634e-19
for name,length,area,lam,cap,geo in (("film ring 2.2 fF",.003,1e-12,9e-8,2.2e-15,3e-9),("film ring 4.7 fF",.003,1e-12,9e-8,4.7e-15,3e-9),("film ring 0.11 fF",.003,1e-12,9e-8,1.1e-16,3e-9),("small ring 1 fF",2e-5,5e-15,2e-7,1e-15,2e-11)):
    kin=4e-7*pi*lam*lam*length/area
    for s in (1.,.5): rows.append((f"{name}, s={s}",s/2*cap/kin*(h/(8*pi*e*e))**2,4*kin/(s*geo),2/s,0.,s/2*(Phi0/2/pi)**2/kin*2*pi/h))
for L,C in ((40,4),(40,40),(100,40)): rows.append((f"bosons d=3 L={L} C={C}",.09*C*L,0.,.578/.09,400/L**4/.09,.09*L))
tab={x.split("|")[0]:x.split("|")[1:] for l in open(sys.argv[1]) if l.startswith("TABLE") for x in l[6:].strip().split(";")}
for n,u,th,r,b,f in rows:
    rho=1.744*(1-th)**1.5*(1+th)**.5*u**.5 if th<1 else 0; z=.568*((r+th/2)/u)**.5+b
    good=th<1 and z<=pi*pi/8*(1-th*th) and rho>=1 and math.exp(2*rho-2)>=4*(1+th*th)/(1-th*th)
    t1=(rho-math.log(410*f))/math.log(10) if good else None; v=best(u,th,1,r,b); t2=(-v-math.log(10*f))/math.log(10) if v<1e8 else None
    o=tab[n]; same=lambda x,s:(x is None)==(s=="none") and (x is None or abs(x-float(s))<=max(.15,.01*abs(x))); ok=same(t1,o[2]) and same(t2,o[3]) and abs(u/float(o[0])-1)<2e-3
    bad+=not ok; print(f"{n}: CaS={u:.4g} log10 t = {t1 if t1 is None else round(t1,1)}, sharper {t2 if t2 is None else round(t2,1)}; program 1: {o[2]}, {o[3]}; agree {ok}")
# exact error for V(x) = a S x^2 + (2 pi k + x)^2/2l, a S = 1, best w; eta does not enter the state
for C,k,l in ((4.,1,20.),(12.,1,20.),(12.,2,10.),(30.,3,12.)):
    th=2*k/l; n=3000; x=np.linspace(-pi,pi,n+2)[1:-1]; dx=x[1]-x[0]; pot=x*x+(2*pi*k+x)**2/2/l
    H=sp.diags([np.full(n-1,-.5/C/dx**2),1/C/dx**2+pot,np.full(n-1,-.5/C/dx**2)],[-1,0,1]).tocsc(); ev,ph=sla.eigsh(H,k=1,sigma=0.); ph=ph[:,0]
    v,w=min((gold(lambda q:logeps(C,th,k,2.,0.,w,math.exp(q)),-9.,-.02)[0],w) for w in [pi*10**(-i/12) for i in range(1,30)])
    s=np.clip((pi-abs(x))/w,0,1); c=np.where(s<.5,2*s*s,1-2*(1-s)**2)*ph; c/=np.linalg.norm(c); eps=np.linalg.norm(H@c-ev[0]*c); bad+=eps>math.exp(v)
    print(f"scalar test C={C} k={k} l={l}: exact error {eps:.2e} <= sharper bound {math.exp(v):.2e} (simple bound {41*math.exp(-1.744*(1-th)**1.5*(1+th)**.5*C**.5):.2e})")
print("RESULT","FAIL %d"%bad if bad else "all tests passed"); sys.exit(1 if bad else 0)

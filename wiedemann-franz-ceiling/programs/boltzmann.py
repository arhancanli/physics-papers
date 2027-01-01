# Direct solution of the linearised Boltzmann equation on an energy grid whose step divides every phonon energy.  Floating point; independent of the proofs.
import sys,math,resource
import numpy as np
from scipy.optimize import brentq,minimize_scalar
rng=np.random.default_rng(20270101); bad=0; L0=math.pi**2/3
def ok(name,cond,text="",fail=False):
    global bad; good=(not cond) if fail else cond; bad+=not good
    print(("ok " if good else "BROKEN ")+name+(" (must fail)" if fail else "")+"  "+text,flush=True)
def grid(h,X=36.): n=int(round(X/h)); return h*np.arange(-n,n+1)
G=lambda x,W: (1+np.cosh(x))/(np.cosh(x)+math.cosh(W))/math.tanh(W/2); g=lambda W: W/(2*math.sinh(W/2)**2); B=lambda W: 1/(2*math.sinh(W/2))
def ham(x,h,lines,g0):                                   # lines: (W, strength, mean cosine)
    n=len(x); H=np.zeros((n,n)); i=np.arange(n); H[i,i]=g0
    for W,a,c in lines:
        m=int(round(W/h)); H[i,i]+=a*G(x,W); j=i[:max(0,n-m)]; H[j,j+m]-=a*c*B(W); H[j+m,j]-=a*c*B(W)
    return H
def iso(lines,g0,h=.25,full=False):
    x=grid(h); s=.5/np.cosh(x/2); H=ham(x,h,lines,g0); S=np.linalg.solve(H,np.stack([s,x*s],1)); sg=h*s@S[:,0]; ka=h*(x*s)@S[:,1]
    return (x,s,S,sg,ka) if full else ka/(L0*sg)
def one(W,c,ratio): h=W/math.ceil(W/.2); return iso([(W,1.,c)],ratio*g(W),h)          # ratio = impurity rate / thermal mean of the phonon rate
# 1. Theorem 1, isotropic
m=0
for _ in range(1200):
    n=rng.integers(1,6); W=.25*rng.integers(1,31,n); m=max(m,iso([(w,10**rng.uniform(-2,2)/g(w),rng.uniform(0,1)) for w in W],10**rng.uniform(-3,2)))
ok("1 Theorem 1, 1200 isotropic spectra, W<=7.5, cosine>=0",m<=1+1e-10,"largest L/L0 %.5f"%m)
m=0
for _ in range(800):
    n=rng.integers(2,6); W=.25*rng.integers(1,81,n); m=max(m,iso([(w,10**rng.uniform(-2,2)/g(w)**rng.uniform(0,1),rng.uniform(0,1)) for w in W],10**rng.uniform(-4,1)))
print("not proved: 800 mixtures of 2 to 5 lines up to W=20, cosine 0 to 1: largest L/L0 %.5f"%m)
# 2. Theorem 1, general Fermi surface: P patches, several lines, elastic scattering between all patches
def patches(Lams,Ws,E,v,h=.5):
    x=grid(h,28.); s=.5/np.cosh(x/2); P,n=len(v),len(x); H=np.kron(np.diag(E.sum(1))-E,np.eye(n))
    for L,W in zip(Lams,Ws):
        k=int(round(W/h)); T=np.diag(np.ones(n-k),k); H+=np.kron(np.diag(L.sum(1)),np.diag(G(x,W)))-np.kron(L,B(W)*(T+T.T))
    z=np.kron(np.ones(P),s); z/=np.linalg.norm(z); H+=np.outer(z,z); b=np.stack([np.kron(v,s),np.kron(v,x*s)],1); S=np.linalg.solve(H,b); return (b[:,1]@S[:,1])/(L0*b[:,0]@S[:,0])
m=0
for _ in range(60):
    P=4; v=rng.normal(size=P); v-=v.mean(); K=rng.integers(1,4); Ls=[]
    for _ in range(K): A=rng.uniform(0,1,(P,P))**3; Ls.append(10**rng.uniform(-1,1)*A@A.T)
    E=rng.uniform(0,1,(P,P)); E=10**rng.uniform(-3,0)*(E+E.T); m=max(m,patches(Ls,.5*rng.integers(1,16,K),E,v))
ok("2 Theorem 1, 60 surfaces of four patches, semidefinite kernels",m<=1+1e-10,"largest L/L0 %.5f"%m)
v=np.array([1.,-1.]); r=patches([np.array([[0,1.],[1.,0]])],[3.],np.array([[0,.005],[.005,0]])*g(3.),v); q=one(3.,-1.,.01)
ok("3 two patches with reversing phonons only",r<=1,"L/L0 %.4f (isotropic solver %.4f)"%(r,q),fail=True); ok("4 patches against isotropic solver",abs(r-q)<1e-6)
def low(C,M=40,P=14):                                     # Proposition 1: kernel |<k|V|k'>|^2 from the correlation function C(r,r') of the scattering potential
    z=rng.normal(size=(P,M))+1j*rng.normal(size=(P,M)); r=z[:,None,:]*z.conj()[None,:,:]; K=np.einsum('abi,ij,abj->ab',r,C,r.conj()).real; return np.linalg.eigvalsh(K)[0]/np.trace(K)
d=np.abs(np.subtract.outer(np.arange(40.),np.arange(40.)))
e1=min(low(np.exp(-d/5)) for _ in range(50)); e2=min(low(np.cos(d*2.)) for _ in range(50)); ok("4a Proposition 1, non-negative correlation",e1>-1e-12,"least eigenvalue/trace %.1e"%e1); ok("4b oscillating correlation",e2>-1e-12,"%.1e"%e2,fail=True)
# 3. Theorem 2: identity and sign for one line of any energy
e=m=0; qmin=9
for _ in range(400):
    W=.25*rng.integers(1,80); c=rng.uniform(0,1); a=1.; g0=10**rng.uniform(-3,1)*max(g(W),1e-3); x,s,S,sg,ka=iso([(W,a,c)],g0,full=True); h=.25
    sm=.5/np.cosh((x-W)/2); p=h*sm@S[:,0]; qq=h*sm@S[:,1]; x2=h*(x*x*s)@S[:,0]; e=max(e,abs(2*ka+x2+4*a*p*qq-math.pi**2*sg)/(math.pi**2*sg)); m=max(m,ka/(L0*sg)); qmin=min(qmin,qq/sg)
ok("5 identity of Theorem 2, 400 cases, W up to 19.75",e<1e-6,"largest relative error %.1e"%e); ok("6 sign of q and L<=L0",qmin>=-1e-12 and m<=1+1e-10,"least q/sigma %.1e, largest L/L0 %.5f"%(qmin,m))
# 4. The exception
def best(f,lo=1.,hi=5.): r=minimize_scalar(lambda W:-f(W),bounds=(lo,hi),method="bounded",options={"xatol":1e-3}); return -r.fun,r.x
T=[best(lambda W:one(W,-1.,r)) for r in (.01,.1,1.)]; print("sharp line, cosine -1, impurity/phonon .01 .1 1:  "+"  ".join("%.3f (W=%.2f)"%t for t in T))
a1=iso([(2.28,1.,-1.)],.01*g(2.28),.19); a2=iso([(2.28,1.,-1.)],.01*g(2.28),.095); ok("7a half the grid step",abs(a1-a2)<1e-6,"%.6f %.6f"%(a1,a2))
ok("7 exception exceeds 1 at ratio .1",T[1][0]<=1,"%.4f"%T[1][0],fail=True)
def lim(W,M=400):
    r=(np.arange(M)+.5)*W/M; n=np.arange(-int(60/W)-2,int(60/W)+3); x=r[:,None]+n*W; w=.25/np.cosh(x/2)**2; sgn=(-1.)**n; return 3/math.pi**2*((sgn*w*x).sum(1)**2/w.sum(1)).sum()/((sgn*w).sum(1)**2/w.sum(1)).sum()
print("limit of few impurities, W=.75 1.5 2 3 4: "+" ".join("%.3f"%lim(W) for W in (.75,1.5,2,3,4))); ok("8 limit against solver at ratio 1e-5, W=3",abs(lim(3.)-one(3.,-1.,1e-5))<2e-3,"%.4f %.4f"%(lim(3.),one(3.,-1.,1e-5)))
def spread(d,ratio,W,n=11,c=-1.):
    h=.05 if d<.3 else .1; Ws=sorted({max(h,h*round(W*(1+d*t)/h)) for t in np.linspace(-1,1,n)}); return iso([(w,1/len(Ws),c) for w in Ws],ratio*np.mean([g(w) for w in Ws]),h)
for d in (.1,.3,.5,.7): print("flat line W(1-d)..W(1+d), cosine -1, d=%g, best W of 1.5(.5)5, ratio .01 .1 1: "%d+"  ".join("%.3f"%max(spread(d,r,W) for W in np.arange(1.5,5.1,.5)) for r in (.01,.1,1.)))
print("sharp line, hardly any impurities (ratio 1e-6): L=L0 at cosine %.4f"%brentq(lambda c:best(lambda W:one(W,c,1e-6))[0]-1,-.9,-.6,xtol=1e-5))
for c in (-.9,-.8,-.7): print("sharp line, cosine %.1f, ratio .01 .1 1: "%c+"  ".join("%.3f"%best(lambda W:one(W,c,r))[0] for r in (.01,.1,1.)))
# 5. Boundary c0(W) of Theorem 1
def R(W,c): h=W/math.ceil(W/.2); x=grid(h); s=.5/np.cosh(x/2); return (1-c)*g(W)*h*(x*s)@np.linalg.solve(ham(x,h,[(W,1.,c)],0.),x*s)/L0
Wb=[1.5,2,2.5,3,4,5,6,7,7.5,8,10,12]; cb=[brentq(lambda c:R(W,c)-1,-.995,.95,xtol=1e-5) for W in Wb]; print("boundary c0: "+"  ".join("%g:%.3f"%t for t in zip(Wb,cb)))
ok("9 boundary below 0 up to W=7.5, above 0 from W=8",cb[8]<0<cb[9]); print("equal ratio 1.23 at every energy is allowed up to W = %.2f, mean cosine -1/3 up to W = %.2f"%(brentq(lambda W:R(W,-.23)-1,3,6),brentq(lambda W:R(W,-1/3)-1,2,6)))
# 6. Bloch model on a sphere: acoustic branch to the Debye energy, cosine 1-q^2/(2 kF^2), qD/kF=2^(1/3); with and without an optical line of cosine 0 at twice the Debye energy
def bloch(t,imp,opt=0.,N=24):                              # t = T/Theta; imp = impurity rate/(thermal mean rate at T=Theta)
    WD=1/t; h=WD/N; u=np.arange(1,N+1)/N; W=WD*u; a=2*u**2/N; c=1-2**(2/3)/2*u**2; g1=sum(p*g(z) for p,z in zip(a,u))   # alpha^2F = 2 (w/wD)^2, weight 1
    L=list(zip(W,a,c))
    if opt: L.append((2*WD,2*opt,0.))
    k=max(1,int(math.ceil(h/.3))); return iso(L,imp*g1,h/k)
ts=(.05,.08,.1,.13,.2,.3,.5,1.); m=0
for o in (0.,1.,10.):
    for imp in (.01,.1): z=[bloch(t,imp,o) for t in ts]; m=max(m,max(z)); print("Bloch model, optical weight %g, impurities %g, T/Theta "%(o,imp)+" ".join("%g:%.3f"%q for q in zip(ts,z)))
ok("10 Bloch model with and without optical line below 1",m<=1+1e-10,"largest %.4f"%m)
if len(sys.argv)>1:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size":9,"font.family":"serif","pdf.fonttype":42}); fig,ax=plt.subplots(1,2,figsize=(6.7,2.9),constrained_layout=True)
    Wg=np.linspace(1,9,49); cg=np.linspace(-1,.5,46); Z=np.array([[one(W,c,.01) for W in Wg] for c in cg]); im=ax[0].contourf(Wg,cg,Z,levels=[0,.4,.6,.8,.9,1,1.1,1.3,1.5,1.7],colors=["#2c4a6e","#4a6f99","#7799bd","#a9c0d6","#d9e3ec","#fbe3c8","#f3b77e","#e0813f","#b5501f"]); fig.colorbar(im,ax=ax[0],label=r"$L/L_0$")
    ax[0].contour(Wg,cg,Z,levels=[1],colors="k",linewidths=1.3); Wf=np.linspace(1.5,9,31); ax[0].plot(Wf,[brentq(lambda c:R(W,c)-1,-.995,.95,xtol=1e-4) for W in Wf],"k--",lw=1.2); ax[0].plot([1,7.601,7.601],[0,0,.5],color="w",lw=1.6)
    ax[0].text(2.0,.2,"ceiling proved\nfor every mixture",color="w"); ax[0].set(xlabel=r"phonon energy / $kT$",ylabel="mean cosine $c$",xlim=(1,9),ylim=(-1,.5))
    t=np.linspace(.12,1,45)
    for r,st in ((.01,"-"),(.1,"--"),(1.,":")): ax[1].plot(t,[one(1/y,-1.,r) for y in t],color="#b5501f",ls=st,label="reversing line, %g"%r)
    tb=np.linspace(.05,1,30); ax[1].plot(tb,[bloch(y,.01) for y in tb],color="#2c4a6e",label="acoustic, 0.01"); ax[1].plot(tb,[bloch(y,.1) for y in tb],color="#2c4a6e",ls="--",label="acoustic, 0.1")
    ax[1].axhline(1,color="k",lw=.8); ax[1].set(xlabel=r"$kT$ / highest phonon energy",ylabel=r"$L/L_0$",xlim=(0,1),ylim=(0,1.8)); ax[1].legend(fontsize=7,frameon=False,loc="lower right"); fig.savefig(sys.argv[1]); fig.savefig(sys.argv[1].replace(".pdf",".png"),dpi=110) if len(sys.argv)>2 else None
print("peak MB %d"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print("RESULT ALL PASSED" if not bad else "RESULT %d BROKEN"%bad); sys.exit(bad>0)

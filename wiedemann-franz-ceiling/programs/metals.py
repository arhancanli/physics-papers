# Section 2 of the paper: the ceiling kappa_e <= L0 sigma T tested with published computed spectra (curves.csv).  Floating point.  Energies in kelvin.
import sys,math,resource,os
import numpy as np
from scipy.optimize import nnls,linprog
rng=np.random.default_rng(1); L0=math.pi**2/3; LSI=2.44301e-8; trap=np.trapezoid; THZ=47.99243; bad=0
def ok(name,cond,text="",fail=False):
    global bad; good=(not cond) if fail else cond; bad+=not good
    print(("ok " if good else "BROKEN ")+name+(" (must fail)" if fail else "")+"  "+text,flush=True)
C={}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"curves.csv")):
    if l[0]!="#": m,c,s,x,y=l.rstrip().split(";"); C.setdefault((m,c),[]).append((float(x),float(y)))
C={k:np.array(v) for k,v in C.items()}
def curve(k,scale=1.,n=400):                              # single-valued, non-negative, uniform grid; quadratic to zero below the first drawn point
    a=C[k]; x=a[:,0]*scale; y=np.maximum(a[:,1],0); x,i=np.unique(x,return_index=True); y=y[i]; top=x[y>.004*y.max()].max(); w=np.linspace(0,top,n+1)[1:]; x0=max(x[0],1e-9); return w,np.where(w<x0,y[0]*(w/x0)**2,np.interp(w,x,y))
b=(math.pi**2-6)/(3*math.pi**2)
def h(W): W=np.clip(W,1e-6,300); return 1/np.tanh(W/2)/(1+b*(np.cosh(W)-1))-W/(2*np.sinh(W/2)**2)
s2=lambda x: np.where(x<1e-4,1,(np.minimum(x,300)/np.sinh(np.clip(x,1e-9,300)))**2); k4=lambda x: s2(x)*x*x
WT=[1.2,1.3,1.4,1.5,2,2.5,3,4,5,6,7,7.5,7.601]; RT=[1.989,1.966,1.922,1.865,1.613,1.466,1.376,1.270,1.201,1.135,1.056,1.010,1.0]   # largest harmless ratio 1-c0(W), from boltzmann.py; W < 1.5: see test 15; 1.989 is used below W=1.2
allowed=lambda W: np.interp(W,WT,RT)
def step3(w,tr,slack):                                     # lowest T from which the integral with h stays >= 0; slack = reading error of tr, taken against us
    lo=4; T=np.arange(lo,201,1.); t=np.maximum(tr-slack,0); hi=tr+slack*(tr>0); B=[q for q in T if trap(np.where(w/q<7.601,t,hi)*h(w/q),w)<0]; return (max(B)+1 if B else lo)
def solve(d,a,c,T,el):                                     # Boltzmann equation: phonon energies d,2d,3d,... (K) with strengths a and mean cosines c, elastic rate el
    d=d/T; m=max(1,math.ceil(d/.25)); hh=d/m; n=int(math.ceil(31/hh)); x=hh*np.arange(-n,n+1); s=.5/np.cosh(x/2); N=len(x); H=np.zeros((N,N)); i=np.arange(N); dia=np.full(N,el); cx=np.cosh(x)
    for k,(ak,ck) in enumerate(zip(a,c)):
        W=(k+1)*d
        if W>60: break
        dia+=ak*(1+cx)/(cx+math.cosh(W))/math.tanh(W/2); p=(k+1)*m
        if p<N: v=-ak*ck/(2*math.sinh(W/2)); j=i[:N-p]; H[j,j+p]+=v; H[j+p,j]+=v
    H[i,i]=dia; S=np.linalg.solve(H,np.stack([s,x*s],1)); return ((x*s)@S[:,1])/(L0*(s@S[:,0]))
def lines(w,y,K): e=w[-1]/K; g=e*np.arange(1,K+1); I=np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*np.diff(w))]); F=lambda z: np.interp(z,w,I); return g,np.maximum(F(np.minimum(g+e/2,w[-1]))-F(g-e/2),0)
def LT(w,out,tr,T,f,fine=1):                               # f = impurity rate / phonon transport rate at 300 K
    K=int(np.clip(w[-1]/(.1*T),4,40))*fine; g,o=lines(w,out,K); _,t=lines(w,tr,K); W=g/300; return solve(g[0],o,np.clip(np.where(o>0,1-t/np.maximum(o,1e-300),0),-1,1),T,f*(t*W/(2*np.sinh(W/2)**2)).sum())
Ts=[10,15,20,30,40,60,80,100,150,200,300,400,600]; fs=[1e-6,1e-3,1e-2,.1,1.]; big=[]
def table(name,w,out,tr): Z=np.array([[LT(w,out,tr,T,f) for T in Ts] for f in fs]); big.append(Z.max()); print(f"  L/L0 {name}: largest {Z.max():.5f}; impurities .001 "+" ".join("%d:%.2f"%(T,z) for T,z in zip(Ts,Z[1]))+" | .1 "+" ".join("%d:%.2f"%(T,z) for T,z in zip(Ts,Z[3])),flush=True)
# 1. Energy by energy, read as isotropic metals: alpha2F against alpha2F_tr
print("1. energy by energy; alpha2F in place of alpha2F_out"); PR={}
for m,lam,ltr in (("Pb-PAO",.77,.62),("Pb-PAO-SOC",1.47,1.33),("Pb-EPW",None,None),("Pb-EPW-SOC",None,1.69),("MgB2",.87,.60)):
    w,a=curve((m,"a2F")); w2,t2=curve((m,"a2Ftr")); t=np.interp(w,w2,t2,right=0); err=.003*max(a.max(),t.max()); ok3=a>.03*a.max(); r=t/np.maximum(a,1e-9); i=np.argmax(np.where(ok3,r,0)); ex=t-a>err
    weak=lambda u,e: next((T for T in range(5,1000) if w[-1]/T<=7.601 and np.all((u-e<=a*allowed(w/T))[ok3])),None); Tw=[weak(t,e) for e in (err,0,-err)];   # reading error in favour, none, against
    PR[m]=dict(w=w,a=a,t=t,ex=ex.mean(),lam=2*trap(a/w,w),ltr=2*trap(t/w,w),r=r,ok=ok3)
    print(f"{m}: lambda {PR[m]['lam']:.3f} (printed {lam}), lambda_tr {PR[m]['ltr']:.3f} (printed {ltr}); highest phonon {w[-1]:.0f} K; alpha2F_tr larger at {100*ex.mean():.0f}% of the energies, by more than 1% of the peak at {100*(t-a>.01*a.max()).mean():.0f}%; largest ratio {r[i]:.2f} at {w[i]:.0f} K; step 2 from {math.ceil(w[-1]/7.601)} K; weaker condition from {Tw[0]}, {Tw[1]}, {Tw[2]} K (reading error in favour, none, against); step 3 from {step3(w,t,err):.0f} K"); table(m,w,a,t)
u=t*.60/PR[m]["ltr"]; exs=(u-a>err).mean(); print(f"MgB2 with alpha2F_tr scaled down to the printed .60: larger at {100*exs:.0f}% of the energies, largest ratio {np.where(ok3,u/np.maximum(a,1e-9),0).max():.2f}, weaker condition from {weak(u,err)}, {weak(u,0)}, {weak(u,-err)} K")
ok("1 printed lambda of three spectra and printed lambda_tr of three within 3%",all(abs(PR[m]["ltr"]/v-1)<.03 for m,v in (("Pb-PAO",.62),("Pb-PAO-SOC",1.33),("Pb-EPW-SOC",1.69))) and all(abs(PR[m]["lam"]/v-1)<.03 for m,v in (("Pb-PAO",.77),("Pb-PAO-SOC",1.47),("MgB2",.87)))); ok("2 step 1 at every energy, Pb without spin-orbit coupling (PAO)",PR["Pb-PAO"]["ex"]==0); ok("3 step 1 at every energy, MgB2, as drawn or scaled",min(PR["MgB2"]["ex"],exs)==0,fail=True)
# 2. Eight metals: alpha2F, rho(T), kappa(T) of Savrasov and Savrasov -> thermal averages of alpha2F_out, alpha2F_in
TAB=dict(Al=(.44,.37,12.29,330),Pb=(1.68,1.19,14.93,75),V=(1.19,1.15,7.95,260),Nb=(1.26,1.17,9.47,200),Ta=(.86,.83,9.05,170),Mo=(.42,.35,8.81,290),Cu=(.14,.13,8.75,230),Pd=(.35,.43,7.34,190))   # lambda, lambda_tr, plasma frequency (eV), Theta_tr (K) as printed
def invert(w,a,T,y,ker,mu,K=6):                              # a(w) r(w), r >= 0 piecewise linear on K nodes: least relative error, weak smoothness
    z=np.linspace(0,w[-1],K); N=np.array([np.interp(w,z,np.eye(K)[k]) for k in range(K)]); A=np.array([[trap(a*n/w*ker(w/(2*q)),w) for n in N] for q in T])/y[:,None]; r,_=nnls(np.vstack([A,mu*np.diff(np.eye(K),2,axis=0)]),np.concatenate([np.ones(len(T)),np.zeros(K-2)]),maxiter=10000); return a*(r@N)
print("2. thermal averages for eight metals"); E={}
for m,(lam,ltr,wp,th) in TAB.items():
    w,a=curve((m,"a2F"),THZ); R=C[(m,"rho")]; Kp=C[(m,"kappa")]; T=np.linspace(max(.22*th,R[0,0]+6,Kp[0,0]+2,15),470,40); av=lambda y,ker: np.array([trap(y/w*ker(w/(2*q)),w) for q in T]); res=[]
    for q in range(60):                                      # q=0: as read; else random reading errors: scales .2%, zero .1% of the axis, temperature .1%
        e=rng.normal(size=6)*(q>0); rho=(np.interp(T,R[:,0]*(1+.001*e[4]),R[:,1])*(1+.002*e[0])+.001*e[1]*R[:,1].max())*1e-8; kap=(np.interp(T,Kp[:,0]*(1+.001*e[5]),Kp[:,1])*(1+.002*e[2])+.001*e[3]*Kp[:,1].max())*100
        S=(wp*1.602177e-19)**2*8.854188e-12*rho/(4*math.pi*1.0545718e-34*1.380649e-23*T); L=rho*kap/T/LSI; Q=math.pi**2/6*S*(1/L-1); tr=invert(w,a,T,S,s2,.02); T4=av(tr,k4); O=Q+T4/3; res.append((1-T4/O,tr,O,S,L,Q))
    c0,tr,O,S,L,Q=res[0]; sd=np.array([v[0] for v in res]).std(0); out=invert(w,a,T,np.maximum(O,1e-9),k4,.05); lt=2*trap(tr/w,w); sc=ltr/lt; sel=[int(np.argmin(abs(T-q*th))) for q in (.3,.5,1.)]; pred=lambda o: 1/(1+6/math.pi**2*(av(o,k4)-av(tr,k4)*sc/3)/(S*sc))
    alt=np.array([[1-t/(Q+t/3) for t in [av(invert(w,a,T,S,s2,.02,K),k4)]][0][sel] for K in (4,5,8,10)]); E[m]=dict(S=S,Q=Q,top=w[-1],T=T/th,c=c0,sd=sd,lam=2*trap(a/w,w)/lam-1,ltr=lt/ltr-1,th=math.sqrt(trap(tr*w,w)/trap(tr/w,w))/th-1,sel=sel,nod=abs(alt-c0[sel]).max(0),uw=pred(a)[sel[0]]/L[sel[0]]-1,fit=pred(out*sc)[sel[0]]/L[sel[0]]-1)
    print(f"{m}: lambda {2*trap(a/w,w):.3f} ({lam}); lambda_tr from rho {lt:.3f} ({ltr}); lambda_out {2*trap(out/w,w):.3f}+-{np.std([2*trap(invert(w,a,T,np.maximum(v[2],1e-9),k4,.05)/w,w) for v in res[:30]]):.3f}; mean cosine "+" ".join("%dK %.2f+-%.2f (nodes %.2f)"%(T[i],c0[i],max(sd[i],.005),d) for i,d in zip(sel,E[m]["nod"]))+f"; whole range {c0.min():.2f}..{c0.max():.2f}; least cosine/error {(c0/np.maximum(sd,.005)).min():.1f}; drawn L/L0 {L[sel[0]]:.3f}, recomputed {(1+E[m]['fit'])*L[sel[0]]:.3f}, with alpha2F for alpha2F_out {(1+E[m]['uw'])*L[sel[0]]:.3f}; step 2 from {math.ceil(w[-1]/7.601)} K; step 3 from {step3(w,tr,.003*a.max()):.0f} K")
    print(f"   mean transport energy from rho {(1+E[m]['th'])*th:.0f} K ({th}); lambda_out from one temperature, alpha2F_out and alpha2F_tr each proportional to alpha2F: "+" ".join("%d K %.3f"%(q,2*trap(a/w,w)*(np.interp(q,T,Q)/trap(a/w*k4(w/(2*q)),w)+np.interp(q,T,S)/trap(a/w*s2(w/(2*q)),w)/3)) for q in (T[0],100,th)))
    table(m,w,np.maximum(out,1e-12),np.minimum(tr,2*out))
X=[m for m in TAB if m!="Pb"]; ok("4 printed lambda of eight metals within 8%",max(abs(E[m]["lam"]) for m in E)<.08); ok("5 printed lambda_tr from the drawn resistivity within 4%, seven metals",max(abs(E[m]["ltr"]) for m in X)<.04,"largest deviation %.1f%%"%(100*max(abs(E[m]["ltr"]) for m in X)))
ok("6 the same for Pb (printed plasma frequency)",abs(E["Pb"]["ltr"])<.04,"factor %.2f"%(1+E["Pb"]["ltr"]),fail=True); ok("7 printed Theta_tr within 7%",max(abs(E[m]["th"]) for m in E)<.07); ok("8 mean cosine not below zero by more than two errors, .3 to 1 Theta_tr",all(E[m]["c"][i]>=-2*max(E[m]["sd"][i],.005) for m in E for i in range(E[m]["sel"][0],E[m]["sel"][2]+1)))
ok("9 number of nodes changes the cosine at .3 Theta_tr by at most .03",max(E[m]["nod"][0] for m in E)<=.03,"largest %.3f"%max(E[m]["nod"][0] for m in E)); ok("10 Pd: velocity-weighted spectra reproduce the drawn L within 3%",abs(E["Pd"]["fit"])<.03,"%+.1f%%"%(100*E["Pd"]["fit"])); ok("11 Pd: alpha2F in place of alpha2F_out does so",abs(E["Pd"]["uw"])<.03,"%+.1f%%"%(100*E["Pd"]["uw"]),fail=True)
# The same averages without any fitted form: all alpha2F_tr >= 0 whose resistivity agrees with the drawn one within eps at 40 temperatures (linear programming)
far=0; print("fit-free intervals of the mean cosine at .3, .5, 1 Theta_tr")
for m,e in E.items():
    T=e["T"]*TAB[m][3]; g=np.linspace(0,e["top"],161)[1:]; A=s2(g/(2*T[:,None]))/e["S"][:,None]; iv=None
    for eps in (.003,.006,.01,.015,.02):
        P=[[linprog(sg*k4(g/(2*T[i]))/e["S"][i],A_ub=np.vstack([A,-A]),b_ub=np.concatenate([np.full(len(T),1+eps),np.full(len(T),eps-1)])) for sg in (1,-1)] for i in e["sel"]]
        if all(p.status==0 for z in P for p in z): iv=[sorted(1-x/(e["Q"][i]/e["S"][i]+x/3) for x in (z[0].fun,-z[1].fun)) for i,z in zip(e["sel"],P)]; break
    d=max(max(l-e["c"][i],e["c"][i]-u,0) for i,(l,u) in zip(e["sel"],iv)) if iv else 9; far=max(far,d); print(f"  {m}: eps {eps} "+" ".join("%.3f..%.3f"%tuple(z) for z in iv or [])+f"; table entry outside by {d:.3f}")
ok("16 table entries at most .02 outside the fit-free intervals",far<=.02,"largest %.3f"%far)
# 3. Solved cases and controls of the solver
ok("12 L<=L0 in all solved cases",max(big)<=1+1e-10,"%d spectra, 13 temperatures, 5 impurity rates; largest %.6f"%(len(big),max(big))); w,a=curve(("Al","a2F"),THZ); z=[LT(w,a,.84*a,T,1e-2,k) for T in (60,300) for k in (1,2)]; ok("13 twice as many phonon lines",max(abs(z[0]-z[1]),abs(z[2]-z[3]))<1e-3,"%.4f %.4f; %.4f %.4f"%tuple(z))
r=solve(300.,[1.],[-1.],100.,.1*3/(2*math.sinh(1.5)**2)); ok("14 a reversing line stays below L0",r<=1,"%.3f (boltzmann.py: 1.307)"%r,fail=True)
def tol(W,c): hh=W/math.ceil(W/.1); n=round(31/hh); x=hh*np.arange(-n,n+1); s=.5/np.cosh(x/2); m=round(W/hh); i=np.arange(len(x)-m); H=np.diag((1+np.cosh(x))/(np.cosh(x)+math.cosh(W))/math.tanh(W/2)); v=-c/(2*math.sinh(W/2)); H[i,i+m]+=v; H[i+m,i]+=v; return (1-c)*W/(2*math.sinh(W/2)**2)*hh*(x*s)@np.linalg.solve(H,x*s)/L0
tv=[tol(.1*k,1-float(allowed(.1*k))) for k in range(2,16)]; ok("15 the ratios used are harmless for phonon energies .2 to 1.5 kT",max(tv)<=1+2e-3,"largest quotient %.4f"%max(tv))
if len(sys.argv)>1:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size":9,"font.family":"serif","pdf.fonttype":42}); fig,ax=plt.subplots(1,2,figsize=(6.7,2.8),constrained_layout=True); col=dict(zip(TAB,["#2c4a6e","#b5501f","#6b8f3c","#8a5fa8","#c79a1e","#3a9a9a","#777777","#000000"]))
    for m,e in E.items(): k=(e["T"]>=.28)&(e["T"]<=1.02); ax[0].plot(e["T"][k],e["c"][k],color=col[m],lw=1.8 if m=="Pd" else 1.1); ax[0].fill_between(e["T"][k],(e["c"]-e["sd"])[k],(e["c"]+e["sd"])[k],color=col[m],alpha=.15,lw=0); ax[0].plot([],[],color=col[m],label=m)
    ax[0].axhline(0,color="k",lw=.7); ax[0].set(xlabel=r"$T/\Theta_{\mathrm{tr}}$",ylabel="mean cosine, thermal average",ylim=(-.1,.36)); ax[0].legend(fontsize=7,frameon=False,ncol=4,loc="lower center")
    for m,c,t in (("Pb-PAO","#2c4a6e","Pb, no spin-orbit"),("Pb-PAO-SOC","#b5501f","Pb, spin-orbit"),("MgB2","#6b8f3c",r"MgB$_2$, as drawn")): p=PR[m]; y=np.where(p["ok"],p["r"],np.nan); ax[1].plot(p["w"]/p["w"][-1],y,color=c,lw=1.1,label=t)
    ax[1].axhline(1,color="k",lw=.7); ax[1].set(xlabel="phonon energy / highest phonon energy",ylabel=r"$\alpha^2F_{\mathrm{tr}}/\alpha^2F$",ylim=(0,2.4)); ax[1].legend(fontsize=7,frameon=False,loc="upper left"); fig.savefig(sys.argv[1]); fig.savefig(sys.argv[2],dpi=110) if len(sys.argv)>2 else None
print("peak MB %d"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print("RESULT ALL PASSED" if not bad else "RESULT %d BROKEN"%bad); sys.exit(bad>0)

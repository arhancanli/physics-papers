"""Figure 1 of the paper (floating point, no part of the proof). usage: figure.py train3e10.npz OUT.pdf
(a) essential spectrum of the linearization at the spiral without weight and with the weight e^{-.8 r}, from the wave train at l=0: the points lam for which (mu+k d)^2+om d-lam+f_u(Q)+f_v(Q)/(1+lam-om d) has a kernel, mu=kappa+i x;
    the pair (u,v) is used, so that lam is an eigenvalue of a matrix. The two outer eigenvalues -.157+-1.302i are the values of two separate discretizations on large disks (Section 11.5).  (b) the pieces of the right inverse in the plane (r,n)."""
import sys, numpy as np, matplotlib
matplotlib.use("pdf"); import matplotlib.pyplot as plt
z=np.load(sys.argv[1]); q=z["q"]; k,om=float(z["k"]),float(z["om"]); N=(len(q)-1)//2; M=60; m=np.arange(-M,M+1); g=1024
c=np.zeros(g,complex); c[np.arange(-N,N+1)%g]=q; Q=(np.fft.ifft(c)*g).real; c[np.arange(-N,N+1)%g]=q/(1-1j*om*np.arange(-N,N+1)); V=(np.fft.ifft(c)*g).real
w=Q-(V+.05)/.8; fu,fv=((1-2*Q)*w+Q*(1-Q))/.03,-Q*(1-Q)/.024; tp=lambda f: (np.fft.fft(f)/g)[(m[:,None]-m[None])%g]; A,B,I=tp(fu),tp(fv),np.eye(len(m))
def spec(kap,xs):
    o=[]
    for x in xs:
        e=np.linalg.eigvals(np.block([[np.diag((kap+1j*x+1j*k*m)**2+1j*om*m)+A,B],[I,np.diag(1j*om*m-1.)]])); e=np.concatenate([e+1j*om*p for p in range(-6,7)]); o.append(e[(e.real>-1.12)&(abs(e.imag)<2.6)])      # x+k p instead of x: lam+i om p
    return np.concatenate(o)
xs=np.linspace(-k/2,k/2,401); e0,e1=spec(0.,xs),spec(.8,xs); print("largest real part without weight %.2e, with weight %.4f"%(e0.real.max(),e1.real.max()))
plt.rcParams.update({"font.size":8,"font.family":"serif","mathtext.fontset":"cm"}); f,(a,b)=plt.subplots(1,2,figsize=(6.6,3.35),gridspec_kw=dict(width_ratios=[1,1.12]))
a.axvspan(-.1,.6,color="#dfe9f7",lw=0); a.axvline(0,color="k",lw=.4); a.axvline(-.1,color="#3b6ea8",lw=.8,ls="--")
a.plot(e0.real,e0.imag,".",ms=.9,color="#b0b0b0"); a.plot(e1.real,e1.imag,".",ms=.9,color="#c0392b")
for x0,y0,h in ((-.1,-.3,.6),(-.1,om-.35,.65),(-.1,-om-.3,.65)): a.add_patch(plt.Rectangle((x0,y0),.35,h,fill=False,lw=.9,ec="#3b6ea8"))
a.plot([0,0,0],[0,om,-om],"kx",ms=5,mew=1.2); a.plot([-.1574]*2,[1.3016,-1.3016],"k+",ms=5,mew=1.)
a.text(.27,.02,r"$\Omega_0$",color="#3b6ea8",va="center"); a.text(.27,om,r"$\mathrm{i}\omega_*+\Omega_1$",color="#3b6ea8",va="center"); a.plot([-1.]*3,[0,om,-om],"o",ms=3,mfc="none",mec="k",mew=.7); a.set_xlim(-1.1,.6); a.set_xticks([-1,-.5,0,.5]); a.set_ylim(-2.4,2.4); a.set_xlabel(r"$\mathrm{Re}\,\lambda$"); a.set_ylabel(r"$\mathrm{Im}\,\lambda$"); a.set_title("(a) spectrum",fontsize=8.5)
# (b): n up to 200, r up to 62
n=np.arange(0,201.); R=62.; b.set_xlim(0,R); b.set_ylim(0,200)
nn=np.array([0,96.]); b.fill_betweenx([0,96],0,36,color="#dfe9f7",lw=0); b.fill_betweenx([0,96],36,R,color="#fbe3d6",lw=0)
h=np.linspace(96,140,60); s=h/4.9-5.3; b.fill_betweenx(h,0,s,color="#dcefdc",lw=0); b.fill_betweenx(h,s,36,color="#dfe9f7",lw=0); b.fill_betweenx(h,36,R,color="#fbe3d6",lw=0)
h=np.linspace(140,200,60); s=h/4.8275+7; b.fill_betweenx(h,0,s,color="#dcefdc",lw=0); b.fill_betweenx(h,s,R,color="#fbe3d6",lw=0)
b.plot([29,29],[0,140],color="#b9552a",lw=.8,ls=":"); b.plot(np.r_[29,200/4.8275],[140,200],color="#b9552a",lw=.8,ls=":"); b.plot([43,43],[0,140],color="#3b6ea8",lw=.8,ls="--"); h=np.array([96,139.]); b.plot(h/4.9-.5,h,color="#2f7d32",lw=.8,ls="-."); h=np.array([140,200.]); b.plot(h/4.8275+10.5,h,color="#2f7d32",lw=.8,ls="-.")
b.axhline(96,color="k",lw=.4); b.axhline(140,color="k",lw=.4)
b.text(14.5,45,"core\n"+r"$A_{\rm c}$, polynomials,"+"\n"+r"$|j|\leq 32$",ha="center",va="center"); b.text(52.8,45,"tail\n"+r"$A_{\rm t}$, $|j|\leq 40$",ha="center",va="center"); b.text(6.,118,"energy\n"+r"$A_{\rm e}$, all $j$",ha="center",va="center",fontsize=7); b.text(15,172,"energy\n"+r"$A_{\rm e}$, all $j$",ha="center",va="center"); b.text(54.5,165,"tail",ha="center",va="center")
b.text(29.3,3,"$29$",fontsize=6.5,color="#b9552a"); b.text(36.2,3,"$36$",fontsize=6.5); b.text(43.3,3,"$43$",fontsize=6.5,color="#3b6ea8"); b.set_xlabel("$r$"); b.set_ylabel(r"$n$   ($\lambda=\lambda_0+\mathrm{i}\omega_* n$)"); b.set_title("(b) where each piece of the inverse is used",fontsize=8.5)
f.tight_layout(w_pad=1.2); f.savefig(sys.argv[2])

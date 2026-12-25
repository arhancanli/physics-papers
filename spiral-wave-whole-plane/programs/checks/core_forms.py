"""Section 9.1, no part of the proof: the matrices of program2/s5_core.py (unit disk and single cells) against a direct evaluation of the operator, written separately; angular modes |m|<=MM (small).
usage: python3 core_forms.py MM OUT2   (OUT2: output folder of program2/run_all2.sh)"""
import sys, os, numpy as np, resource
from scipy.special import eval_jacobi, jacobi
MM=sys.argv[1]
MB=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == "darwin" else 10)
def guard():
    if MB()>500: print("stop: %.0f MB"%MB()); sys.exit(1)
C2=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","program2","")
D=os.path.join(sys.argv[2],"")
sys.path.insert(0,C2); src=open(C2+"s5_core.py").read().split("names = (")[0]
sys.argv=["s5",D+"ser.npz",D+"sol.npz","none",MM,"50","100","120",".12",".18","24","7","14","5","13"]; ns={}; exec(compile(src,"s5","exec"),ns)
rng=np.random.default_rng(7); M=int(MM); m=ns["m"]; L_=len(m); om=ns["om"]; sol=ns["sol"]; nodes=ns["nodes"]; al,b,ep=.8,.05,.03
NT=1024; th=2*np.pi*np.arange(NT)/NT; ang=np.exp(1j*np.outer(m,th))
mu=sol["m"]; kk=1/(1-1j*om*mu); K_=1/(1-1j*om*m); s_nodes=sol["nodes"]; sag=sol["ag"]
from numpy.polynomial import legendre as Lg, polynomial as Pl
def pot(u,v): w=u-(v+b)/al; t=u*(1-u); return ((1-2*u)*w+t)/ep,-t/(al*ep)
# bubbles with my own integration: b_n''=normalised P_n, b_n(-1)=b_n'(-1)=0
def bub(n,x):
    c=np.zeros(n+1); c[n]=np.sqrt((2*n+1)/2); d1=Lg.legint(c,lbnd=-1); d0=Lg.legint(d1,lbnd=-1); return Lg.legval(x,d0),Lg.legval(x,d1),Lg.legval(x,c)
def herm(x): return np.array([(2-3*x+x**3)/4,(1-x-x*x+x**3)/4,(2+3*x-x**3)/4,(-1-x+x*x+x**3)/4]),np.array([1.5*x,(-1+3*x)/2,-1.5*x,(1+3*x)/2])
def phase(r):  # integral of the piecewise linear gauge slope from 1 to r (r<=60)
    g=np.r_[1.,s_nodes[(s_nodes>1)&(s_nodes<r)],r]; a=np.interp(g,s_nodes,sag); return ((a[1:]+a[:-1])/2*np.diff(g)).sum()
def ufield(r):   # Fourier coefficients in theta of the approximate spiral at radius r in (1,60)
    k=np.searchsorted(s_nodes,r)-1; e=(s_nodes[k+1]-s_nodes[k])/2; x=np.array([(r-s_nodes[k])/e-1]); h=herm(x)[0][:,0]; c=h[0]*sol["y"][k,0]+e*h[1]*sol["y"][k,1]+h[2]*sol["y"][k+1,0]+e*h[3]*sol["y"][k+1,1]
    for n in range(sol["b"].shape[1]): c=c+bub(n+2,x)[0][0]*sol["b"][k,n]
    return c*np.exp(1j*mu*phase(r))
def syn(c,ms): return (c@np.exp(1j*np.outer(ms,th))).real
def check_cell(j):
    guard()
    T,H,Gz=ns["cell"](j); r0,r1=nodes[j],nodes[j+1]; e=(r1-r0)/2; nb=8; x_=rng.normal(size=T.shape[0])+1j*rng.normal(size=T.shape[0]); X=x_.reshape(nb+4,L_); gx,gw=np.polynomial.legendre.leggauss(40); tot=0.; Pr=np.zeros((10,L_),complex); zz=0.
    for x,w in zip(gx,gw):
        r=(r0+r1)/2+e*x; xa=np.array([x]); h0,h2=herm(xa); v0=[h0[0,0],e*h0[1,0]]+[bub(n,xa)[0][0] for n in range(2,nb+2)]+[h0[2,0],e*h0[3,0]]; v2=[h2[0,0]/e**2,h2[1,0]/e]+[bub(n,xa)[2][0]/e**2 for n in range(2,nb+2)]+[h2[2,0]/e**2,h2[3,0]/e]
        W=np.array(v0)@X; W2=np.array(v2)@X; c=ufield(r) if r<60 else None
        if c is None: ser=ns["ser"]; q=sum(ser["Q"][i,0]*r**-i for i in range(19)); mq=np.arange(-300,301); c=q*np.exp(1j*mq*(ns["phi"][j]+(ns["ag"][j]*(r-r0)+(ns["ag"][j+1]-ns["ag"][j])*(r-r0)**2/(4*e)))); U=syn(c,mq); V=syn(c/(1-1j*om*mq),mq)
        else: U=syn(c,mu); V=syn(c*kk,mu)
        p,q=pot(U,V); g=(W2+(.25-m**2)/r**2*W+1j*om*m*W)@ang+p*(W@ang)+q*((W*K_)@ang); gm=np.fft.fft(g)/NT; tot+=w*e*(abs(gm)**2).sum(); zz+=w*e*(abs(W)**2).sum()
        for n in range(10): Pr[n]+=w*e*np.sqrt((2*n+1)/2/e)*Lg.legval(x,np.eye(10)[n])*gm[m%NT]
    a=np.vdot(x_,T@x_).real; bb=tot-(abs(Pr)**2).sum(); hx=(H@x_).reshape(10,L_); print("cell r=%.2f: |(1-P)LEx|^2 matrix %.12e direct %.12e rel %.1e ; |Hx-direct|/|Hx| %.1e ; |z|^2 rel %.1e"%(r0,a,bb,a/bb-1,np.linalg.norm(hx-Pr)/np.linalg.norm(Pr),np.vdot(x_,Gz@x_).real/zz-1),flush=True)
def check_disc():
    T,H,q2,Gz,E=ns["disc"](); n0=13; D=L_*n0; x_=rng.normal(size=D+1)+1j*rng.normal(size=D+1); X=x_[:D].reshape(L_,n0); s=x_[D]; gx,gw=np.polynomial.legendre.leggauss(110); tot=0; zz=0; Pr=np.zeros((L_,12),complex); val=np.zeros(L_,complex); der=val*0
    pol=[[None]*n0 for _ in m]
    def rad(a,j,r):  # stable: Jacobi derivatives; Lap(r^m f(r^2))=r^m(4 r^2 f''+4(m+1)f')
        mm=abs(a); y=2*r*r-1; N_=np.sqrt(2*(mm+2*j+1)); f=eval_jacobi(j,0,mm,y); f1=(j+mm+1)*eval_jacobi(j-1,1,mm+1,y) if j>0 else 0.; f2=(j+mm+1)*(j+mm+2)*eval_jacobi(j-2,2,mm+2,y) if j>1 else 0.
        return N_*r**mm*f, N_*(mm*r**(mm-1)*f+2*r**(mm+1)*f1 if mm else 2*r*f1), N_*r**mm*(4*r*r*f2+4*(mm+1)*f1)
    pcache={}
    keep=[]
    for x,w in zip(gx,gw):
        r=(1+x)/2; ww=w/2*r; v=np.array([[rad(a,j,r) for j in range(n0)] for a in m]); Z=(X*v[:,:,0]).sum(1); Lz=(X*v[:,:,2]).sum(1); nj=sol["nj"]
        c=np.array([sum(sol["d"][i,j]*np.sqrt(2*(abs(a)+2*j+1))*r**abs(a)*eval_jacobi(j,0,abs(a),2*r*r-1) for j in range(nj[i])) if nj[i] else 0 for i,a in enumerate(mu)]); g0=np.array([sum(sol["g0"][i,j]*np.sqrt(2*(abs(a)+2*j+1))*r**abs(a)*eval_jacobi(j,0,abs(a),2*r*r-1) for j in range(min(nj[i],5))) if nj[i] else 0 for i,a in enumerate(mu)])
        U=syn(c,mu); V=syn(c*kk,mu); p,q=pot(U,V); g=(Lz+1j*om*m*Z)@ang+p*(Z@ang)+q*((Z*K_)@ang)-s*syn(g0,mu); gm=np.fft.fft(g)/NT; tot+=ww*(abs(gm)**2).sum(); zz+=ww*(abs(Z)**2).sum(); Pr+=ww*v[:,:12,0]*gm[m%NT][:,None]; keep.append((ww,v[:,:12,0],gm))
    a=np.vdot(x_,T@x_).real; bb=0.
    for ww,v0,gm in keep: gm=gm.copy(); gm[m%NT]-=(Pr*v0).sum(1); bb+=ww*(abs(gm)**2).sum()
    hx=(H@x_).reshape(L_,12); e1=np.array([[rad(a_,j,1.) for j in range(n0)] for a_ in m]); y=np.r_[(X*e1[:,:,0]).sum(1),(X*(e1[:,:,1]+e1[:,:,0]/2)).sum(1)]
    print("disc: matrix %.12e direct %.12e rel %.1e ; H %.1e ; |z|^2 %.1e ; data at r=1 %.1e ; |g0| %.12f"%(a,bb,a/bb-1,np.linalg.norm(hx-Pr)/np.linalg.norm(Pr),np.vdot(x_,Gz@x_).real/zz-1,np.linalg.norm(E@x_-y)/np.linalg.norm(y),np.linalg.norm(sol["g0"])),flush=True)
guard(); check_disc()
for j in (0, 3, 11, 62, 119, 120, 199, 239): check_cell(j)          # cells beginning at r = 1, 1.75, 5.5, 31, 59.5, 60, 99.5, 119.5
print("RESULT core_forms done, %.0f MB"%MB())

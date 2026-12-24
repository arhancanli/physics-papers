"""Program 2 (written separately from program 1): the same matrix elements by other formulas.
G^2 in closed form; orbit integrals by six-point Gauss quadrature on every cell between the points of a shifted grid in u; the response integral by a
trapezoidal rule in t = ln x (fast Fourier transform) instead of residues; accumulation along diagonals.
python second.py OUTNAME A invh na theta threads COLUMNS.log ...
Assumptions on the library: sine and cosine of NumPy have absolute error <= 4u, the FFT has relative error <= 10 u log2(N) in the 2-norm (u = 2^-53)."""
import sys, os, json, time, ctypes, resource
import numpy as np
from numpy.ctypeslib import ndpointer
from flint import arb, acb, ctx
ctx.prec=220
name,A,q,na,theta,nthreads=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),arb(sys.argv[5]),int(sys.argv[6]); start=time.time(); U=2.**-53
folder=os.path.dirname(os.path.abspath(name)); libfile=os.path.join(folder,'diag_%d.so'%os.getpid()); src=os.path.join(os.path.dirname(os.path.abspath(__file__)),'acc2.c')
assert os.system(os.environ.get('CC','cc')+f' -O3 -march=native -ffp-contract=off -shared -fPIC -pthread -o {libfile} {src}')==0; clib=ctypes.CDLL(libfile); os.remove(libfile); dp=ndpointer(np.float64,flags='C'); clib.diag_add.argtypes=[ctypes.c_long]*3+[dp]*5
omega=acb(arb('0.878886'),arb('0.127205')); w0=complex(0.878886,0.127205); PI=arb.pi(); Jm=A*q; n=2*Jm+1; alpha=np.arange(-Jm,Jm+1)/q
def D(x): return float(x)          # rounding of a ball of radius < 1e-25 to double: relative error <= 2u
def Kball(k):      # K = |Gamma(5/4+i a/2)/Gamma(7/4+i a/2)|^2/2, a=k/q, from the logarithms of the Gamma function
    s=acb(0,arb(k)/(2*q)); return (2*((acb(1.25)+s).lgamma()-(acb(1.75)+s).lgamma()).real).exp()/2
Kb=[Kball(k) for k in range(Jm+1)]; Kd=np.array([D(v) for v in Kb]); rootK=np.sqrt(np.concatenate([Kd[:0:-1],Kd])); K0=Kd[0]*(1+1e-14)
# normalisation: 2 pi C0 = 2 pi / int over velocities of v_theta^6 e^{7/2-7v^2/2}
g=arb(7); CN=2*PI/((2*PI/g).sqrt()*(g/2).exp()*(2/g)**(g/2)*(g/2).gamma()/2)
# grid in t; aliases of eta are at distance NF/q
NF=4096; dt=2*PI*q/NF; T0=-10; tt=[T0+dt*i for i in range(NF)]; x=[(acb(t)+acb(0,theta)).exp() for t in tt]; xd=np.array([complex(D(v.real),D(v.imag)) for v in x]); H=[1/(1+1/v**4) for v in x]
Hd=np.array([complex(D(v.real),D(v.imag)) for v in H]); Hq=[v*(1-v) for v in H]; Hqd=np.array([complex(D(v.real),D(v.imag)) for v in Hq]); wx=np.array([complex(D(v.real),D(v.imag)) for v in [omega*s for s in x]]); del x,H,Hq
sn=float((theta+omega.arg()).sin())*(1-1e-12); dist=NF/q-2*A; rate=min(float(arb.pi()/4-theta),float(theta+omega.arg())); assert dist*rate>90; top=T0+float(dt)*NF
kk=np.arange(-2*Jm,2*Jm+1); shift=np.array([complex(D(c),D(s)) for s,c in [(arb(int(k))*T0/q).sin_cos() for k in kk]])*D(dt)*NF
cover=[]
for fn in sys.argv[7:]:
    for l in open(fn):
        f=l.split()
        if f and f[0]=='COL': d=dict(zip(f[3::2],f[4::2])); assert d['ok']=='True'; h=1.05*(1.06+1/1.06)/2; cover.append((1.05-h+2*h*int(f[1])/int(f[2]),1.05-h+2*h*(int(f[1])+1)/int(f[2]),float(d['J']),float(d['yu']),float(d['th'])))
cover=np.array(cover)
gauss=[arb.legendre_p_root(6,i,True) for i in range(6)]
def orbit(a,nu):
    """points u_i=(i+1/2)du, i<nu/2: y, chi, Delta, dchi/du, and kappa, Omega, in balls"""
    du=2*PI/nu; half=nu//2; s2=(2*a).sinh(); ct=(2*a).cosh()/s2; c=(s2/(2*a)).log()/2
    def rates(u):
        w=u.cos(); y=c-a*w; Gsq=(2/a)*(ct+w-(2*a*w).exp()/s2)/(1-w*w); G=Gsq.sqrt(); e=y.exp(); return y,e/G,1/(e*G)
    def cell(lo,L):
        s=[arb(0),arb(0)]
        for xi,wi in gauss: _,r1,r2=rates(lo+L*(1+xi)/2); s[0]+=wi*L/2*r1; s[1]+=wi*L/2*r2
        return s
    I1=[];I2=[];s1=arb(0);s2_=arb(0)
    for i in range(half+1):
        lo,L=(arb(0),du/2) if i==0 else (du*(i-arb(1)/2),du) if i<half else (PI-du/2,du/2)
        r=cell(lo,L); s1=s1+r[0]; s2_=s2_+r[1]
        if i<half: I1.append(s1); I2.append(s2_)
    pts=[rates(du*(i+arb(1)/2)) for i in range(half)]; kap=PI/s1; Om=s2_/s1
    return [p[0] for p in pts],[kap*v for v in I1],[b-Om*v for v,b in zip(I1,I2)],[kap*p[1] for p in pts],kap,Om
def width(a):
    u=np.linspace(0,np.pi,801)[1:-1]; w=np.cos(u); G=np.sqrt((2/a)*(1/np.tanh(2*a)+w-np.exp(2*a*w)/np.sinh(2*a))/(1-w*w)) if a>.02 else np.full(799,2**.5); y=.5*np.log(np.sinh(2*a)/(2*a))-a*w; r=np.exp(y)/G; return np.max(a*np.sin(u)*r.mean()/r)
Dg=np.zeros((2*n-1)*2*n); Dh=np.zeros((2*n-1)*2*n); mass=arb(0); tail=0.; count=0; amp=0.; parts=[]; worst=-1e9; hd=1/q; radius=0.
for idx in range(na):
    r_,w_=arb.legendre_p_root(na,idx,True); a=arb('1.05')*(1+r_); ad=float(a); sel=cover[(cover[:,0]-1e-9<=ad)&(cover[:,1]+1e-9>=ad)]; J,yu,tw=sel[:,2].max(),sel[:,3].max(),sel[:,4].max()
    L=int(min(1.03*A*width(ad)+85,1120)); nu=2*int(np.ceil((L*J+A*yu+2*tw+48/.13)/2)); nu=max(nu,900); worst=max(worst,.13*(L*J+A*yu+2*tw-nu))
    y,chi,delta,chid,kap,Om=orbit(a,nu); half=nu//2
    c_=np.pi/nu; rho=.26/(2*c_)*2*.999; quad=8*max(J,tw)*rho**-11./(rho-1)*c_*(half+1)*2.2; radius=max(radius,max(float(v.rad()) for v in chi),max(float(v.rad()) for v in delta),quad); assert quad<1e-18
    s2=(2*a).sinh(); W=(s2/(2*a)).log()+2*a*(2*a).cosh()/s2-1; dW=4*(2*a).cosh()/s2-1/a-4*a/s2**2; mu=CN*arb('1.05')*w_*dW/2*(-g*W/2).exp()/kap
    m1=2*sum([v*(-yy).exp() for v,yy in zip(chid,y)],arb(0))/nu; mass+=mu*m1; m1d=float(m1)*(1+1e-13); mud=float(mu)*(1+1e-13)
    yd,cd,dd=[np.array([D(v) for v in z]) for z in (y,chi,delta)]; e0=np.array([D(2*v*(-yy/2).exp()/nu) for v,yy in zip(chid,y)]); mh=e0.sum()*(1+1e-10)
    ls=np.arange(-L,L+1); cosm=np.cos(2*dd[None,:]-np.outer(ls,cd)); ay=np.outer(yd,alpha[Jm:]); Q=(cosm@(e0[:,None]*np.cos(ay)))+1j*(cosm@(e0[:,None]*np.sin(ay))); del cosm,ay
    eQ=(1.5*U*(half+20)+3*U*(np.abs(yd).max()*A+(L+2)*3.2)+20*U)*mh*1.5+np.exp(.13*(L*J+A*yu+2*tw-nu))*20*J
    e2=(np.abs(Q)**2)*Kd; row=mud*18*e2.max(1); keep=np.nonzero(row>1e-13)[0]; lo,hi=keep[0],keep[-1]+1
    while True:
        rest=np.max(m1d*Kd-e2[lo:hi].sum(0))
        if mud*18*rest<3e-10 or (lo==0 and hi==2*L+1): break
        lo,hi=max(lo-8,0),min(hi+8,2*L+1)
    while hi-lo>40 and mud*18*np.max(m1d*Kd-e2[lo+4:hi-4].sum(0))<2e-10: lo+=4; hi-=4
    rest=max(np.max(m1d*Kd-e2[lo:hi].sum(0)),0); m=hi-lo; ps=m1d**.5+m**.5*eQ; tail+=mud*(rest+K0*(2*ps*m**.5*eQ+m*eQ**2+8*(m+10)*U*ps*ps)); wgt=mu/(2*PI*q); wgd=D(wgt)
    Qf=np.concatenate([Q[lo:hi,:0:-1].conj(),Q[lo:hi]],1); big=0.; Fmax=np.zeros((2,2*n-1))
    for i in range(0,m,128):
        l_=ls[lo:hi][i:i+128]; nub=[int(l)*kap+2*Om for l in l_]; nud=np.array([D(v) for v in nub])[:,None]; c7=np.array([D(7*v-12) for v in nub])[:,None]
        den=1/(nud-wx); num=c7*Hd-8*Hqd; R=num*den; R1=R*den*xd
        F=np.fft.fft(R,axis=1)/NF; F1=np.fft.fft(R1,axis=1)/NF      # exponent -: entry j belongs to eta=-j h
        F=F[:,(-kk)%NF]*shift*wgd; F1=F1[:,(-kk)%NF]*shift*wgd
        env=((np.abs(c7)*np.abs(Hd)+8*np.abs(Hqd))*np.abs(den)); big=max(big,float(env.max())*(1+7/2.)); numin=np.abs(nud).min(); Fmax=np.maximum(Fmax,[np.abs(F).max(0),np.abs(F1).max(0)])
        ends=float(4*np.exp(-40)*30/numin+(7*np.abs(nud).max()+12)*1.2*np.exp(-top)); assert ends<1e-12
        Z=np.empty((len(l_),2,n)); Z[:,0]=Qf[i:i+128].real; Z[:,1]=Qf[i:i+128].imag
        clib.diag_add(len(l_),n,nthreads,np.ascontiguousarray(Z.ravel()),np.ascontiguousarray(F).view(np.float64).ravel(),np.ascontiguousarray(F1).view(np.float64).ravel(),Dg,Dh)
    # error of F: 60u relative in the integrand, FFT 10u log2 N, ends and aliases; norm of the matrix error by row sums
    span=float(dt)*NF; eF=wgd*(span*big*(60+120)*U+1e-12+1e4*np.exp(-rate*dist)); eF1=eF*10
    sF=[Fmax[i].sum()+(2*n-1)*e for i,e in enumerate((eF,eF1))]
    parts.append((K0*sF[0]*ps*ps,K0*sF[1]*ps*ps,K0*sF[0]*(2*m**.5*eQ*ps+m*eQ**2),K0*sF[1]*(2*m**.5*eQ*ps+m*eQ**2),K0*n*eF*ps*ps,K0*n*eF1*ps*ps)); count+=m
    if idx%25==24: print('orbit %d of %d, u-points %d, harmonics so far %d, %.0f s'%(idx+1,na,nu,count,time.time()-start),flush=True)
S=np.sum(parts,0); gam=1.5*2*(count+60)*U; err=(S[0]*gam+S[2]+S[4])*(1+1e-6)+1e-12; err1=(S[1]*gam+S[3]+S[5])*(1+1e-6)+1e-12
def full(d):
    d=d.reshape(2*n-1,2,n); X=np.zeros((n,n),complex); b=np.arange(n)
    for s in range(2*n-1):
        k=s-(n-1); bb=b[max(0,-k):(n-1-k)//2+1]; v=d[s,0,bb]+1j*d[s,1,bb]; X[bb,bb+k]=v; X[n-1-bb-k,n-1-bb]=v      # k(-a,-b)=k(b,a)
    return X*rootK[:,None]*rootK
np.savez(name+'.npz',M=full(Dg),M1=full(Dh)); assert radius<1e-17 and worst<-40
json.dump(dict(A=A,invh=q,na=na,theta=sys.argv[5],om=['0.878886','0.127205'],err=float(err),err1=float(err1),tail_over_S=float(tail*(1+1e-9)),harmonics=int(count),mass_minus_1=float(mass-1),alias=float(worst),radius=float(radius)),open(name+'.json','w'),indent=1)
print('RESULT second A=%d h=1/%d na=%d theta=%s error<=%.3e derivative<=%.3e tail/S<=%.3e mass-1=%.4e alias e^%.0f harmonics=%d time=%.0fs rss=%d OK'%(A,q,na,sys.argv[5],err,err1,tail,float(mass-1),worst,count,time.time()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))

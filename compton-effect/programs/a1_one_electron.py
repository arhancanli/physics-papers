"""One electron in one dimension with a quantised field (0, 1, 2 photons), H = (p+sqrt(a)A)^2+V+H_f/a. The exact motion in time is
compared with the vertex state Theta (A^2 term only, H_el exact). usage: a1_one_electron.py K PA ALPHA   (PA = 1 with the term p.A, 0 without)"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys, time, numpy as np
from guard import guard, check
LIM=300   # MB, checked during the run
guard(LIM)
eigh=np.linalg.eigh
def run(a, K, pA=1.0, Nx=128, L=60.0, dq=0.25, T=10.0):
    dx=L/Nx; x=(np.arange(Nx)-Nx//2)*dx; p=2*np.pi*np.fft.fftfreq(Nx,dx)
    V=-1.6/np.sqrt(x*x+1.0)
    Hel=np.real(np.fft.ifft((p**2)[:,None]*np.fft.fft(np.eye(Nx),axis=0),axis=0)); Hel=(Hel+Hel.T)/2+np.diag(V)
    E,U=eigh(Hel); phi=U[:,0]
    q=np.arange(-5,6)*dq; F=np.cos(np.pi*q/2.8)**2; F/=np.linalg.norm(F)
    kf=K+a*q
    umax=4*K*K+6*K; u=np.arange(-2.0,min(umax,0.93*K/a),dq); kb=-(K-a*u)
    kv=np.array([0.15,0.3,0.5,0.8,2.4*K]); kv=np.concatenate([kv,-kv])   # coarse extra modes: dressing
    ko=np.concatenate([kb,kv]); nf,no=len(kf),len(ko); nb=len(kb)
    w=lambda k,d: 0.5*np.sqrt(d/(2*np.abs(k)))
    sf=w(kf,a*dq); so=np.concatenate([w(kb,a*dq), w(kv,0.15)])
    ef=np.exp(1j*np.outer(kf,x)); eo=np.exp(1j*np.outer(ko,x)); wf=np.abs(kf)/a; wo=np.abs(ko)/a
    sef=sf[:,None]*ef; seo=so[:,None]*eo; csef=sef.conj(); cseo=seo.conj()
    c0=(sf**2).sum()+(so**2).sum(); cf=(so**2).sum(); co=(sf**2).sum()
    def A(s):
        z,f,o,t=s
        return [ (sef*f).sum(0)+(seo*o).sum(0), csef*z+(seo[None]*t).sum(1), cseo*z+(sef[:,None]*t).sum(0), csef[:,None]*o[None]+cseo[None]*f[:,None] ]
    P=lambda s:[np.fft.ifft(p*np.fft.fft(y,axis=-1),axis=-1) for y in s]
    K2=lambda s:[np.fft.ifft(p*p*np.fft.fft(y,axis=-1),axis=-1) for y in s]
    e2=wf[:,None]+wo[None]
    def H(s):
        r=np.sqrt(a)*pA; d=[a*c0,a*cf,a*co,0.0]; en=[0.0,wf[:,None],wo[:,None],e2[:,:,None]]
        As=A(s); o=A(As)
        for i in range(4): o[i]*=a; o[i]+=r*np.fft.ifft(p*np.fft.fft(As[i],axis=-1),axis=-1); As[i]=None
        Y=P(s); Y=A(Y)
        for i in range(4):
            o[i]+=r*Y[i]; Y[i]=None
            o[i]+=np.fft.ifft(p*p*np.fft.fft(s[i],axis=-1),axis=-1); o[i]+=(V+en[i]-d[i])*s[i]
        return o
    lin=lambda c,s,e,t:[c*y+e*z for y,z in zip(s,t)]
    ip=lambda s,t:sum(np.vdot(y,z) for y,z in zip(s,t))
    zero=[np.zeros(Nx,complex),np.zeros((nf,Nx),complex),np.zeros((no,Nx),complex),np.zeros((nf,no,Nx),complex)]
    # ground state: imaginary-time free, by Lanczos (30 steps, restarted)
    # ground state by the fixed point g = phi - (H0-Eg)^{-1} P^perp (W g) in the eigenbasis of H_el
    def W(y):
        h=H(y)
        for i in range(4): h[i]-=np.fft.ifft(p*p*np.fft.fft(y[i],axis=-1),axis=-1); h[i]-=(V+Ew[i])*y[i]
        return h
    g=[z.copy() for z in zero]; g[0]=phi.astype(complex); Eg=E[0]; Ew=[0.0,wf[:,None],wo[:,None],e2[:,:,None]]
    for it in range(60):
        r=W(g); Eg=E[0]+np.vdot(phi,r[0]).real; n=[]
        for i in range(4):
            c=(r[i]@U)/(-(E+Ew[i]-Eg)+(1e99 if False else 0)) if i else (r[0]@U)/np.where(np.arange(Nx)==0,1.0,Eg-E)
            if i==0: c[0]=1.0
            n.append(c@U.T)
        dl=lin(1,n,-1,g); dl=np.sqrt(ip(dl,dl).real); g=n
        if dl<1e-12: break
    n=np.sqrt(ip(g,g).real); g=[y/n for y in g]
    h=H(g); res=lin(1,h,-Eg,g); res=np.sqrt(ip(res,res).real); ov=np.sqrt(max(0,1-abs(np.vdot(phi,g[0]))**2)); del r,h,n,dl
    # initial state a*(f_t0) Phi
    ft=F*np.exp(1j*wf*T); s=[z.copy() for z in zero]
    s[1]=ft[:,None]*g[0][None]; s[3]=ft[:,None,None]*g[2][None]
    # Chebyshev evolution over 2T
    lo=-1.6-2; hi=(p**2).max()+e2.max()+ 4*np.sqrt(a)*np.abs(p).max()*np.sqrt(c0)+4*a*c0+5
    mid,hw=(hi+lo)/2,(hi-lo)/2; dt=2*T/12
    z=hw*dt; nc=int(z+12*z**(1/3)+14); mt=4*nc; th=2*np.pi*np.arange(mt)/mt; cs=np.fft.fft(np.exp(-1j*z*np.cos(th)))[:nc]/mt; cs[1:]*=2   # Chebyshev coefficients
    Hn=lambda s:[(h-mid*y)/hw for h,y in zip(H(s),s)]
    for st in range(12):
        T0=s; T1=Hn(s); out=lin(cs[0],T0,cs[1],T1)
        for n in range(2,nc):
            h=Hn(T1); T2=[2*b-c for b,c in zip(h,T0)]
            for o_,t_ in zip(out,T2): o_+=cs[n]*t_
            T0,T1=T1,T2
        s=[y*np.exp(-1j*mid*dt) for y in out]; check(LIM)
    nrm=np.sqrt(ip(s,s).real)
    # vertex state Theta_j(T), solved mode by mode in the eigenbasis of H_el (vertex 2 a s_i s_j e^{i(k_i-k_j)x})
    Th=np.zeros((nb,Nx),complex)
    for i in range(nf):
        src=2*a*sf[i]*so[:nb,None]*ef[i][None]*eo[:nb].conj()*phi[None]
        c=src@U                              # coefficients (j,n)
        D=E[None]+wo[:nb,None]-E[0]-wf[i]     # phase difference
        amp=np.where(np.abs(D)<1e-9,-1j*2*T,(np.exp(-1j*D*2*T)-1)/np.where(np.abs(D)<1e-9,1,D))
        Th+=F[i]*np.exp(1j*wf[i]*T)*np.exp(-1j*wf[i]*2*T)*((c*amp)@U.T)
    back=s[2][:nb]*np.exp(1j*Eg*2*T)
    err=np.linalg.norm(back-Th)/np.linalg.norm(Th); PT=np.linalg.norm(Th)**2; PB=np.linalg.norm(back)**2
    dT=(np.abs(Th)**2).sum(1); dB=(np.abs(back)**2).sum(1)
    absorbed=np.linalg.norm(s[0])
    return dict(a=a,K=K,PT=PT,PB=PB,ratio=PB/PT,err=err,L1=np.abs(dT-dB).sum()/dT.sum(),PTa=PT/a**4,mean_u=(u*dB).sum()/dB.sum(),mean_uT=(u*dT).sum()/dT.sum(),Q2=4*K*K,ov=ov,res=res,absn=absorbed,norm=nrm,nb=nb,nc=nc,MB=check(LIM))
if __name__=="__main__":
    K=float(sys.argv[1]); pA=float(sys.argv[2])
    for a in [float(z) for z in sys.argv[3:]]:
        guard(LIM); t=time.time(); r=run(a,K,pA)
        print(" ".join(f"{k}={v:.5g}" for k,v in r.items()),f"sec={time.time()-t:.0f}",flush=True)
    print("RESULT a1 done",flush=True)

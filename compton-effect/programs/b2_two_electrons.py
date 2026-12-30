"""TWO electrons in one dimension (soft Coulomb forces, spin singlet). usage: b2_two_electrons.py A   or   b2_two_electrons.py B ALPHA ...
Part A: S(Q,E) against the Compton profile of the two electrons, propagation on a grid. Part B: the same atom in a quantised field (0, 1, 2 photons; p.A complete;
A^2 between 1 and 1 and between 0 and 2 photons), exact Chebyshev evolution in the eigenbasis of H_el against Theta; momentum of the recoil electron. Units: a_0/2, 4 Ry."""
import sys,time; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from guard import guard, rss
import numpy as np
LIM=300; guard(LIM)
Z=2.0
def atom(L,N,m):
    dx=L/N; x=(np.arange(N)-N//2)*dx; p=2*np.pi*np.fft.fftfreq(N,dx)
    T=np.real(np.fft.ifft((p**2)[:,None]*np.fft.fft(np.eye(N),axis=0),axis=0)); h=(T+T.T)/2+np.diag(-Z/np.sqrt(x*x+1)); e,c=np.linalg.eigh(h); c=c[:,:m]; e=e[:m]
    I,J=np.triu_indices(m); W=1/np.sqrt((x[:,None]-x[None])**2+1)
    def bas(k0,k1):
        i,j=I[k0:k1],J[k0:k1]; b=c[:,None,i]*c[None,:,j]; b=b+c[:,None,j]*c[None,:,i]; return (b/np.where(i==j,2,np.sqrt(2))).reshape(N*N,-1)
    n=len(I); B=np.empty((N*N,n),np.float32); B[:]=bas(0,n); H=(B.T*W.reshape(-1).astype(np.float32))@B; H=H.astype(float); H[np.arange(n),np.arange(n)]+=e[I]+e[J]
    E,U=np.linalg.eigh((H+H.T)/2); return x,p,dx,E,B,U.astype(np.float32)
def partA():
    L,N=40.0,256; dx=L/N; x=(np.arange(N)-N//2)*dx; p=2*np.pi*np.fft.fftfreq(N,dx); P2=p[:,None]**2+p[None]**2
    V=-Z/np.sqrt(x[:,None]**2+1)-Z/np.sqrt(x[None]**2+1)+1/np.sqrt((x[:,None]-x[None])**2+1)
    f=np.exp(-(x[:,None]**2+x[None]**2)/3).astype(complex)
    for dt,n in [(0.1,250),(0.03,250),(0.01,200)]:
        eT,eV=np.exp(-dt*P2),np.exp(-dt*V/2)
        for _ in range(n): f=eV*np.fft.ifft2(eT*np.fft.fft2(eV*f)); f/=np.sqrt((abs(f)**2).sum()*dx*dx)
    f=f.real; Hf=np.fft.ifft2(P2*np.fft.fft2(f)).real+V*f; E0=(f*Hf).sum()*dx*dx; res=np.sqrt(((Hf-E0*f)**2).sum())*dx
    print(f"A ground state E0={E0:.6f} residual {res:.1e}")
    ft=np.fft.fft2(f); n1=(abs(ft)**2).sum(1); n1/=n1.sum(); s2=(n1*p*p).sum()
    for Q in [2.0,4.0,8.0]:
        psi=(np.exp(1j*Q*x)[:,None]+np.exp(1j*Q*x)[None])*f; S0=(abs(psi)**2).sum()*dx*dx
        m1=((abs(np.fft.fft2(psi))**2*P2).sum()/N**2+(abs(psi)**2*V).sum())*dx*dx-E0*S0; out=[]
        y=psi.copy(); T=0; M=200; dt=(4.0/(2*Q))/M; eT,eV=np.exp(-1j*dt*P2),np.exp(-1j*dt*V/2); want={50:1.0,100:2.0,200:4.0}
        for it in range(1,M+1):
            y=eV*np.fft.ifft2(eT*np.fft.fft2(eV*y))
            if it in want:
                tau=want[it]; ch=(psi.conj()*y).sum()*dx*dx*np.exp(1j*tau/(2*Q)*(E0+Q*Q)); Jh=2*(n1*np.cos(p*tau)).sum(); out.append((tau,abs(np.conj(ch)-Jh)))
        print(f"A Q={Q}: weight {S0:.6f} (N=2)  mean/(N Q^2) {m1/(2*Q*Q):.6f}  <p^2>={s2:.4f}  Q*|chi-J| at tau=1,2,4: "+" ".join(f"{Q*d:.4f}" for _,d in out),flush=True)
def partB(a,K=1.0,L=16.0,N=48,m=24,Ecut=13.0,dq=0.4,T=6.5):
    t0=time.time(); x,p,dx,E,B,U=atom(L,N,m); n=int((E-E[0]<Ecut).sum()); E=E[:n]; Phi=(B@U[:,:n])/dx; del B,U
    Phi=Phi.reshape(N,N,n)*np.sqrt(dx*dx); PPhi=np.fft.ifft(p[:,None,None]*np.fft.fft(Phi,axis=0),axis=0).astype(np.complex64)  # normalised to sum=1
    Ph=Phi.reshape(N*N,n); PPh=PPhi.reshape(N*N,n); X1=np.repeat(x,N)
    def M(q): return 2*(Ph.T@(np.exp(1j*q*X1)[:,None].astype(np.complex64)*Ph))                    # sum_j e^{iq x_j}
    def D(q): e=np.exp(1j*q*X1)[:,None].astype(np.complex64); return 2*(PPh.conj().T@(e*Ph)+Ph.T@(e*PPh))   # sum_j {p_j,e^{iq x_j}}
    q=np.arange(-4,5)*dq; F=np.cos(np.pi*q/4)**2; F/=np.linalg.norm(F); kf=K+a*q; u=np.arange(-4,34)*dq; u=u[u<0.93*K/a]; kb=-(K-a*u); kv=np.array([.3,.8,2.4*K,-.3,-.8,-2.4*K])
    w=lambda k,d:0.5*np.sqrt(d/(2*np.abs(k))); sf=w(kf,a*dq); sb=w(kb,a*dq); sv=w(kv,.4)
    ko=np.concatenate([kb,kv]); so=np.concatenate([sb,sv]); nf,nb,no=len(kf),len(kb),len(ko); k1=np.concatenate([kf,ko]); s1=np.concatenate([sf,so]); w1=np.abs(k1)/a; w2=w1[:nf,None]+w1[None,nf:]
    Df=[np.sqrt(a)*sf[i]*D(kf[i]) for i in range(nf)]; Do=[np.sqrt(a)*so[i]*D(ko[i]) for i in range(no)]    # absorb photon: D ; emit: D^+
    # A^2: 1->1  2a s_k s_k' sum_j e^{i(k-k')x_j}, k,k' in f u b ; 0<->2: 2a s_f s_b sum_j e^{-i(kf+kb)x_j}
    kk=np.concatenate([kf,kb]); ss=np.concatenate([sf,sb]); nk=nf+nb
    lat={}                                                       # differences on a lattice
    for i in range(nk):
        for j in range(nk): lat.setdefault(round((kk[j]-kk[i])/(a*dq)*1e3),[]).append((i,j))   # from photon j to photon i: e^{i(k_j-k_i)x}
    ML={d:M(d*a*dq/1e3) for d in lat if d>=0}
    lat={d:np.array(v) for d,v in lat.items()}
    lt={}
    for i in range(nf):
        for j in range(nb): lt.setdefault(round((kf[i]+kb[j])/(a*dq)*1e3),[]).append((i,j))
    lt={d:np.array(v) for d,v in lt.items()}
    getM=lambda d: ML[d] if d in ML else ML[-d].conj()            # M(-q)=conj M(q) (real functions)
    rss(LIM)
    def H(z,y,t):                                                # z (n), y (n,1-photon), t (n,nf,no)
        z_=E*z; y_=(E[:,None]+w1[None])*y; t_=(E[:,None,None]+w2[None])*t
        for d,ij in lat.items():                                 # one photon -> one photon
            i,j=ij[:,0],ij[:,1]; np.add.at(y_.T,i,((getM(d)@(y[:,j]*ss[j]))*(2*a*ss[i])).T)
        for d,ij in lt.items():
            i,j=ij[:,0],ij[:,1]; c=2*a*sf[i]*sb[j]; Mq=getM(d) if (d in ML or -d in ML) else M(d*a*dq/1e3); z_=z_+Mq@(t[:,i,j]*c).sum(1); t_[:,i,j]+=(Mq.conj().T@z)[:,None]*c
        for i in range(nf):
            z_=z_+Df[i]@y[:,i]; y_[:,i]+=Df[i].conj().T@z; y_[:,nf:]+=Df[i]@t[:,i,:]; t_[:,i,:]+=Df[i].conj().T@y[:,nf:]
        for j in range(no):
            z_=z_+Do[j]@y[:,nf+j]; y_[:,nf+j]+=Do[j].conj().T@z; y_[:,:nf]+=Do[j]@t[:,:,j]; t_[:,:,j]+=Do[j].conj().T@y[:,:nf]
        return z_,y_,t_
    # ground state: fixed point g = -(H0-Eg)^{-1}(W g) orthogonal to phi
    g=[np.zeros(n,np.complex128),np.zeros((n,nf+no),np.complex128),np.zeros((n,nf,no),np.complex128)]; g[0][0]=1; Eg=E[0]
    for it in range(25):
        h=H(*g); r0=h[0]-E*g[0]; r1=h[1]-(E[:,None]+w1)*g[1]; r2=h[2]-(E[:,None,None]+w2)*g[2]; Eg=E[0]+r0[0].real
        z=r0/np.where(np.arange(n)==0,1,Eg-E); z[0]=1; new=[z,r1/(Eg-E[:,None]-w1),r2/(Eg-E[:,None,None]-w2)]; dl=np.sqrt(sum((abs(u_-v)**2).sum() for u_,v in zip(new,g))); g=new
        if dl<1e-9: break
    nr=np.sqrt(sum((abs(v)**2).sum() for v in g)); g=[v/nr for v in g]
    ft=F*np.exp(1j*w1[:nf]*T); s=[np.zeros(n,complex),np.zeros((n,nf+no),complex),np.zeros((n,nf,no),complex)]; s[1][:,:nf]=g[0][:,None]*ft; s[2]=g[1][:,None,nf:]*ft[None,:,None]
    lo=E[0]-3; hi=E[-1]+w2.max()+6; mid,hw=(hi+lo)/2,(hi-lo)/2; steps=4; dt=2*T/steps; zc=hw*dt; nc=int(zc+10*zc**(1/3)+12); mt=4*nc; th=2*np.pi*np.arange(mt)/mt; cs=np.fft.fft(np.exp(-1j*zc*np.cos(th)))[:nc]/mt; cs[1:]*=2
    Hn=lambda s:[(h-mid*y)/hw for h,y in zip(H(*s),s)]
    for st in range(steps):
        T0=s; T1=Hn(s); out=[cs[0]*u_+cs[1]*v for u_,v in zip(T0,T1)]
        for k in range(2,nc):
            T2=[2*h-c for h,c in zip(Hn(T1),T0)]
            for o,t_ in zip(out,T2): o+=cs[k]*t_
            T0,T1=T1,T2
        s=[y*np.exp(-1j*mid*dt) for y in out]; rss(LIM)
    nrm=np.sqrt(sum((abs(v)**2).sum() for v in s))
    Th=np.zeros((n,nb),complex)
    for i in range(nf):
        for j in range(nb):
            v=2*a*sf[i]*sb[j]*getM(round((kf[i]-kb[j])/(a*dq)*1e3))[:,0] if True else 0
            Dl=E+w1[nf+j]-E[0]-w1[i]; amp=np.where(abs(Dl)<1e-9,-2j*T,(np.exp(-2j*Dl*T)-1)/np.where(abs(Dl)<1e-9,1,Dl)); Th[:,j]+=F[i]*np.exp(-1j*w1[i]*T)*v*amp
    back=s[1][:,nf:nf+nb]*np.exp(2j*Eg*T); err=np.linalg.norm(back-Th)/np.linalg.norm(Th); PT,PB=np.linalg.norm(Th)**2,np.linalg.norm(back)**2
    Sm=abs(getM(round(2*K/(a*dq)*1e3)) if round(2*K/(a*dq)*1e3) in ML else M(2*K))[:,0]**2; pred=np.pi**2/(4*K*K)*Sm.sum()
    dB=(abs(back)**2).sum(0); mB=(u*dB).sum()/dB.sum(); mS=(Sm*(E-E[0])).sum()/Sm.sum()
    # recoil electron: momentum distribution of the exact back-scattered part
    G=(Ph@back.astype(np.complex64)).reshape(N,N,nb); G=np.fft.fft2(G,axes=(0,1)); G=abs(G)**2; pl=(K-kb)          # light lost k0-k'
    pr=[]
    for R in [1.0,1.5,2.0]:
        near=0
        for j in range(nb): c=abs(p-pl[j])<R; ok=c[:,None]|c[None]; near+=G[:,:,j][ok].sum()
        pr.append(near/G.sum())
    coh=abs(back[0])**2; print(f"B a={a}: err(norm)={err:.4f} |back|^2/|Theta|^2={PB/PT:.4f} |Theta|^2/a^4={PT/a**4:.4f} closed prediction pi^2/(4K^2) S_tot={pred:.4f} (S_tot={Sm.sum():.4f}) mean loss {mB:.3f} (S: {mS:.3f}, N Q^2/S_tot {2*4*K*K/Sm.sum():.3f}) unshifted part {coh.sum()/PB:.4f} (S: {Sm[0]/Sm.sum():.4f}) recoil within R=1,1.5,2: {pr[0]:.3f} {pr[1]:.3f} {pr[2]:.3f} norm {nrm:.6f} n={n} nb={nb} it={it} nc={nc}x{steps} MB={rss():.0f} s={time.time()-t0:.0f}",flush=True)
if sys.argv[1]=='A': partA()
else:
    for a in map(float,sys.argv[2:]): guard(LIM); partB(a)
print("RESULT b2",sys.argv[1],"done")

# Lemma 5.1 (tail of all low states) and the bound (5.5) for the rate, for a particle on a circle.
# (a) local three-point Laplacian: the identity e^F H e^-F is exact with kappa_eff, so the lemma holds exactly.
# (b) spectral Laplacian: same potentials; the kinetic matrix is not local, a jump of v leaves a floor in the tail.
import numpy as np, scipy.linalg as la
rng=np.random.default_rng(1); q=360; h=2*np.pi/q; x=h*np.arange(q); a1=.6
kk=np.fft.fftfreq(q,1/q); Ks=np.real(np.fft.ifft((kk**2)[:,None]*np.fft.fft(np.eye(q),axis=0),axis=0))
Kf=(2*np.eye(q)-np.roll(np.eye(q),1,0)-np.roll(np.eye(q),-1,0))/h**2
low=lambda A: la.eigh(A,eigvals_only=True,subset_by_index=[0,0])[0]
res={'local':[],'spectral':[]}; ctl=0
for trial in range(16):
    U=10**rng.uniform(-2.3,-.5); m=np.minimum(abs(x-1.6),abs(x-4.7)); B=(m<=a1)
    v=rng.uniform(1,3)*B+.4*sum(rng.normal()*np.cos(i*x+rng.uniform(0,6)) for i in range(1,4))*(~B)
    for name,K in (('local',Kf),('spectral',Ks)):
        H=U/2*K+np.diag(v); ev,W=la.eigh(H); E=ev[0]; lo,hi=0,5
        for _ in range(14):
            G=(lo+hi)/2
            if low(H-G*np.diag(B*1.))-E>=-G/16: lo=G
            else: hi=G
        G=lo
        if G<1e-2: continue
        kap=np.sqrt(G/2/U); ke=2/h*np.arcsinh(kap*h/2)       # discrete slope with (e^{ke h/2}-e^{-ke h/2})/h = kap
        P=W[:,ev<=E+G/2]; F=ke*np.maximum(a1-m,0); tail=np.linalg.norm(np.exp(F)[:,None]*P,2)
        P2=W[:,ev<=E+3*G]; F2=1.8*F; 
        if name=='local': ctl=max(ctl,np.linalg.norm(np.exp(F2)[:,None]*P2,2))
        de=.1; chi=((x>1.6)&(x<4.7))*np.clip((m-de)/de,0,1); C=P.T@((H*chi)-(H.T*chi).T)@P; rate=np.linalg.norm(C,2)
        e=np.exp(-ke*(a1-2*de)); Vm=max(0,-v.min())
        bd=U/de*2*e*e*np.sqrt(2/U)*(np.sqrt(4*(E+Vm)+3*G)+np.sqrt(.75*G))
        res[name].append((tail,rate/bd,P.shape[1],F.max(),abs(P[m<.02]).max()))
for n in res:
    b=np.array(res[n]); print(n,'cases',len(b),'max||e^F P||=%.3g'%b[:,0].max(),'max rate/bound=%.3g'%b[:,1].max(),'max dim',int(b[:,2].max()),'max F=%.1f'%b[:,3].max(),'largest amplitude at the barrier top %.1e'%b[:,4].max())
print('control (energies up to 3G, slope x1.8): max||e^F P||=%.3g must exceed 2'%ctl)
b=np.array(res['local']); print('RESULT','PASS' if b[:,0].max()<=2 and b[:,1].max()<=1 and ctl>2 else 'CHECK')

# Quantum rotors: ring of 4 rotors (d=1, slabs of 2 layers, all four positions), all states below E+G/2, neutral sector, Fourier grid.
# (4.5) with the constants of Section 4; Lemma 5.1 (tail of the whole spectral subspace); the rate i[H,chi] for the TRUE winding number (principal differences).
import numpy as np, scipy.sparse.linalg as sl, resource
from math import pi
M=36; k=np.fft.fftfreq(M,1/M); th=2*pi*np.arange(M)/M
t1,t2,t3=np.meshgrid(th,th,th,indexing='ij'); T=[t1,t2,t3,0*t1]
n1,n2,n3=np.meshgrid(k,k,k,indexing='ij'); kin=n1**2+n2**2+n3**2+(n1+n2+n3)**2
d=[T[(j+1)%4]-T[j] for j in range(4)]; V=-sum(np.cos(x) for x in d)
a=np.array([abs(np.exp(1j*T[j])+np.exp(1j*T[(j+1)%4]))/2 for j in range(4)]); m=a.min(0)
w=np.rint(sum(np.angle(np.exp(1j*x)) for x in d)/(2*pi)).astype(int)
I=(2/2**.5+1/2)/4; Gam=4.; B=2.; N=4; ok=True
def op(U,extra=0):
    P=V+extra
    return sl.LinearOperator((M**3,)*2,matvec=lambda v:(np.fft.ifftn(U/2*kin*np.fft.fftn(v.reshape(M,M,M))).real+P*v.reshape(M,M,M)).ravel(),dtype=float)
for U in (.004,.01,.03):
    beta=(U/2)**.5*I; best=None
    for a2 in np.arange(.3,.96,.05):
        for a1 in np.arange(.2,a2-.04,.05):
            for t in (.4,.6,.8,1.):
                y=(1-t/2)*(1-a2*a2)
                if y<=beta: continue
                mu=(y/beta)**.5-1; g=t*mu*(y/(1+mu)-beta); G=Gam*g/2; kap=(G*B/2/U)**.5; nu=4/pi*(a2-a1)*kap
                q0=pi**2/4*np.exp(-2*nu)*(Gam*t*mu*beta+G)
                if N*q0<=G/16 and (best is None or kap*a1>best[0]): best=(kap*a1,a1,a2,t,mu,g,G,kap,q0)
    if best is None: print('U=%g: no admissible parameters'%U); continue
    F0,a1,a2,t,mu,g,G,kap,q0=best
    ev,W=sl.eigsh(op(U),k=24,which='SA',tol=1e-11,ncv=60); o=np.argsort(ev); ev=ev[o]; W=W[:,o]; E=ev[0]
    nlow=int((ev<=E+G/2).sum()); P=W[:,:nlow]; full='all' if nlow<24 else 'at least'
    l41=sl.eigsh(op(U,-G*(m<=a1)),k=1,which='SA',tol=1e-9)[0][0]-E+N*q0
    F=(kap*np.maximum(a1-m,0)).ravel(); tail=np.linalg.norm(np.exp(F)[:,None]*P,2); bad=np.linalg.norm((np.exp(F)*(F>0))[:,None]*P,2)
    rows=[]
    for de in (.05,.1):
        p1=np.clip((m-de)/de,0,1); Fz=kap*(a1-2*de)
        bd=U/(de*B**.5)*2*np.exp(-2*Fz)*(2/U)**.5*((4*N+3*G)**.5+(.75*G)**.5)
        for q in (0,1):
            c=(P.T*(((w==q)*p1).ravel()))@P if q else np.eye(nlow)-(P.T*((1-(w==0)*p1).ravel()))@P
            R=(ev[:nlow,None]-ev[None,:nlow])*c; rows.append(np.linalg.norm(R,2)/bd)
    good=l41>=-1e-7 and tail<=2 and bad**2<=3 and max(rows)<=1; ok&=good
    print('U/J=%g a1=%.2f a2=%.2f G=%.3f kap*a1=%.2f | (4.5) slack %.4f | states below E+G/2: %s %d | |e^F P|=%.4f (<=2) bad part^2=%.2e (<=3) | max rate/bound %.2e'%(U,a1,a2,G,F0,l41,full,nlow,tail,bad**2,max(rows)),flush=True)
# Second part: Lemma 4 and the rate with the LARGEST G for which (4.5) in the form H-E >= G 1_Bad - G/16 is true, so that many states lie below E+G/2.
ctl2=0
for U,a1 in ((.01,.6),(.02,.6),(.05,.5)):
    B1=(m<=a1); E=sl.eigsh(op(U),k=1,which='SA',tol=1e-10)[0][0]; lo,hi=0.,6.
    for _ in range(9):
        G=(lo+hi)/2
        if sl.eigsh(op(U,-G*B1),k=1,which='SA',tol=1e-6)[0][0]-E>=-G/16: lo=G
        else: hi=G
    G=lo; kap=(G*B/2/U)**.5; ev,W=sl.eigsh(op(U),k=60,which='SA',tol=1e-11,ncv=125); o=np.argsort(ev); ev=ev[o]; W=W[:,o]; nlow=int((ev<=E+G/2).sum()); P=W[:,:nlow]
    F=(kap*np.maximum(a1-m,0)).ravel(); nrm=lambda s: np.linalg.norm(np.exp(s*F)[:,None]*P,2); bad=np.linalg.norm((np.exp(F)*(F>0))[:,None]*P,2); rows=[]
    for de in (.03,.06,.1):
        p1=np.clip((m-de)/de,0,1); Fz=kap*(a1-2*de); bd=U/(de*B**.5)*2*np.exp(-2*Fz)*(2/U)**.5*((4*N+3*G)**.5+(.75*G)**.5)
        for q in (0,1):
            c=(P.T*(((w==q)*p1).ravel()))@P if q else (P.T*((1-(w==0)*p1).ravel()))@P
            rows.append(np.linalg.norm((ev[:nlow,None]-ev[None,:nlow])*c,2)/bd)
    ctl2=max(ctl2,nrm(2.)); good=nrm(1.)<=2 and bad**2<=3 and max(rows)<=1; ok&=good
    print('U/J=%g a1=%.1f largest G=%.2f F max=%.1f states below E+G/2: %d%s | |e^F P|=%.3f (<=2), slope x1.3: %.3g, x2: %.3g | bad part^2=%.3g (<=3) | weight of winding 1 at most %.1e | max rate/bound %.2e'%(U,a1,G,F.max(),nlow,'' if nlow<60 else ' or more',nrm(1.),nrm(1.3),nrm(2.),bad**2,np.linalg.norm(P[(w==1).ravel()],2)**2,max(rows)),flush=True)
print('CONTROL slope doubled: largest |e^2F P|=%.3g must exceed 2'%ctl2)
print('RESULT','PASS' if ok and ctl2>2 else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

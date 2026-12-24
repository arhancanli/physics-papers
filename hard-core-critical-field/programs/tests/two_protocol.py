# Test set two: the measurement formula (5.21) with P = Delta + V + zeta and the feedback of Section 10, k = U^(-1)(Omega Z + Q_2/2), N = Z + b W^(1/2) vartheta(h) W^(1/2), as an IDENTITY, by exact moments of the discrete rounds.
# Ring of 4 (16 states), random phases with flux, random W, V, random state without fixed particle number. Controls: order of the rounds reversed; N with entries between the sublattices. Floating point.
import numpy as np, sys, resource
rng=np.random.default_rng(5); n=4; eps=np.array([1,-1,1,-1.]); sm=np.array([[0,1],[0,0.]])
def op(x): 
    M=np.eye(1)
    for i in range(n): M=np.kron(M,sm if i==x else np.eye(2))
    return M.astype(complex)
S=[op(x) for x in range(n)]; A=rng.uniform(-np.pi,np.pi,n); h=np.zeros((n,n),complex); H=np.zeros((16,16),complex); bonds=[]
for x in range(n):
    y=(x+1)%n; h[x,y]+=np.exp(1j*A[x]); h[y,x]+=np.exp(-1j*A[x]); Bb=np.exp(1j*A[x])*S[x].T@S[y]; Bb=Bb+Bb.conj().T; H-=Bb; bonds.append((x,y,Bb))
def fh(f,M=h): l,u=np.linalg.eigh(M); return (u*f(l))@u.conj().T
D=2*np.eye(n)-h; gam=.2; W=rng.uniform(.3,1,n)*.35; V=rng.uniform(0,.3,n); P=D+np.diag(V)+gam*np.eye(n); b=.2; w=np.diag(W**.5)
chi=fh(lambda t:np.sin(t*t/4*1.3)); ct=fh(lambda t:np.cos(t*t/4*1.3)); q=np.eye(n)-b*D; om=fh(lambda t:(((2+gam)**2-t*t)/(2+gam))**.5); Q1=chi@np.diag(W)@chi; Q2=ct@w@q@w@ct; Q=Q1+Q2
l,u=np.linalg.eigh(om); Z=u@((u.conj().T@Q1@u)/(l[:,None]+l[None,:]))@u.conj().T; G=fh(lambda t:.7+.3*np.cos(t)); N0=Z+b*w@G@w
s=.9; print("om Z + Z om - Q1 %.0e; N between sublattices %.0e; smallest eigenvalue of U_s %.3f"%(abs(om@Z+Z@om-Q1).max(),max(abs(N0[0,1]),abs(N0[1,2])),np.linalg.eigvalsh(P-s*Q)[0]))
R0=om@Z+Q2/2; Kf=lambda x:np.linalg.solve(P-x*Q,R0)
def run(nr,N,psi,rev=False):
    e=s/nr; Vh=np.eye(n,dtype=complex); Ts=[];Vs=[]          # Vh at midpoints by RK4 with half steps
    def rk(V0,x,d): f=lambda x,V:-V@Kf(x); k1=f(x,V0);k2=f(x+d/2,V0+d/2*k1);k3=f(x+d/2,V0+d/2*k2);k4=f(x+d,V0+d*k3); return V0+d/6*(k1+2*k2+2*k3+k4)
    for i in range(nr): x=(i+.5)*e; Vm=rk(Vh,i*e,e/2); Ts.append(Vm@Kf(x)); Vs.append(Vm); Vh=rk(Vm,x,e/2)
    dev=max(abs(Vm.conj().T@P@Vm-(P-(i+.5)*e*Q)).max() for i,Vm in enumerate(Vs)); rho=np.outer(psi,psi.conj()); F=np.zeros((n,16,16),complex); M=np.zeros((n,n),complex); rhs=dist=reg=0.; e0=np.trace(H@rho).real; Nd=np.diag(N).real; Ni=np.linalg.inv(N)
    for i in (range(nr) if rev else range(nr-1,-1,-1)):
        x=(i+.5)*e; lam=.5*np.log(1+x*Nd); el=np.diag(np.exp(-lam)); Dm=el@N@el; ld,ud=np.linalg.eigh(Dm); r=(ud*ld**.5)@ud.conj().T; ri=(ud*ld**-.5)@ud.conj().T; T=Ts[i]
        C=np.array([[np.trace((S[a]@S[c].T+S[c].T@S[a])@rho)/2 for c in range(n)] for a in range(n)]); Ch=el@C@el; sx=np.zeros(n)
        for a,c,Bb in bonds: v=np.trace(Bb@rho).real/2; sx[a]+=v; sx[c]+=v
        X=T.conj().T@P@Vs[i]; rhs+=e*(np.trace(Ch@(X+X.conj().T)).real-.5*np.trace(T.conj().T@P@T@Ni).real); dist+=e*(np.diag(Dm).real*sx).sum(); reg=max(reg,abs(.5*np.trace(C@(np.diag(W)@h+h@np.diag(W))).real-(W*sx).sum()))
        c0=T@el@ri*e**.5/2
        for j in range(n):
            L=sum(r[j,a]*S[a] for a in range(n))
            for X,ph in ((L+L.conj().T,1),(-1j*(L-L.conj().T),1j)):
                xl,xu=np.linalg.eigh(X); c=c0[:,j]*ph; dmp=np.exp(-e*(xl[:,None]-xl[None,:])**2/8); mean=dmp*(xl[:,None]+xl[None,:])/2*e**.5; rt=xu.conj().T@rho@xu; Ft=xu.conj().T@F@xu
                g=np.array([(np.diag(Ft[a])*xl).sum() for a in range(n)])*e**.5; M=M+np.outer(g,c.conj())+np.outer(c,g.conj())+np.outer(c,c.conj())*(1+e*(np.diag(rt).real*xl**2).sum())
                Ft=Ft*dmp+c[:,None,None]*(rt*mean)[None]; rt=rt*dmp; rho=xu@rt@xu.conj().T; F=xu@Ft@xu.conj().T
    cross=np.array([[np.trace(S[y]@F[x].conj().T) for y in range(n)] for x in range(n)])       # E[conj f_x s_y]
    lhs=2*np.sum(cross*P).real-np.trace(P@M).real; return lhs,rhs,np.trace(H@rho).real-e0,dist,dev,reg
psi=rng.normal(size=16)+1j*rng.normal(size=16); psi/=np.linalg.norm(psi)
for nr in (12,24,48,96):
    a=run(nr,N0,psi); print("rounds %3d: value of the pointer %.6f, formula %.6f, diff %.1e | energy destroyed %.6f, formula %.6f, diff %.1e | Vh*PVh-U %.0e | regain identity %.0e"%(nr,a[0],a[1],a[0]-a[1],a[2],a[3],a[2]-a[3],a[4],a[5]),flush=True)
a=run(96,N0,psi,rev=True); print("CONTROL time order reversed, 96 rounds: diff %.1e"%(a[0]-a[1])); od=.3*np.linalg.eigvalsh(N0)[0]/2*h; print('smallest eigenvalue of N %.3f, of the changed N %.3f'%(np.linalg.eigvalsh(N0)[0],np.linalg.eigvalsh(N0+od)[0])); a=run(96,N0+od,psi); print("CONTROL N with entries between the sublattices, 96 rounds: energy diff %.1e (must not vanish)"%(a[2]-a[3]))
ev,U_=np.linalg.eigh(H); H0=np.zeros((16,16)); 
for x in range(n): B0=S[x].T@S[(x+1)%n]; H0=H0-(B0+B0.conj().T).real
E0=np.linalg.eigvalsh(H0)[0]; a=run(48,N0,U_[:,0]); print("ground state, E(A)-E(0)+(sum V+4 gam)/4 = %.4f >= right side of (5.21) %.4f"%(ev[0]-E0+(V.sum()+4*gam)/4,a[1]-a[3]))

print("RESULT two_protocol, memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))

"""Section 9.5, no part of the proof: wave train, orders 1..5 of the far field and the symbols T_j, R of the outer region by direct inversion (no bordering), written separately from programs 1 and 2.
usage: python3 far_field.py START.npz   (START.npz = data/start.npz, starting value)
z=sum over |m|<=M; L=D^2+D/r+d^2/r^2+om d+fu(U)+fv(U)K, D=dr+a(r)d"""
import numpy as np, time, sys
om=1.3660379085573; a_,b_,e_=.8,.05,.03; N=256; m=np.fft.fftfreq(N,1/N); mz=m.copy(); mz[N//2]=0; t0=time.time()
E=np.eye(N); four=lambda s: np.real(np.fft.ifft(s[:,None]*np.fft.fft(E,axis=0),axis=0)); D1=four(1j*mz); D2=four(-m*m); K=four(1/(1-1j*om*mz))
def f(u,v): w=u-(v+b_)/a_; t=u*(1-u); return t*w/e_,((1-2*u)*w+t)/e_,-t/(a_*e_)
z=np.load(sys.argv[1]); q=z["U"][-6]; q=np.fft.irfft(np.r_[np.fft.rfft(q)[:len(q)//2],np.zeros(N//2+1-len(q)//2)]*N/len(q),n=N); k=.5
ref=D1@q; q0=q.copy()
def solve(om,q,k):
    K=four(1/(1-1j*om*mz))
    for i in range(40):
        v=K@q; g,fu,fv=f(q,v); r=np.r_[k*k*D2@q+om*D1@q+g,ref@(q-q0)]; J=np.zeros((N+1,N+1)); J[:N,:N]=k*k*D2+om*D1+np.diag(fu)+fv[:,None]*K; J[:N,N]=2*k*D2@q; J[N,:N]=ref
        s=np.linalg.solve(J,-r); st=min(1,.5/abs(s).max()); q=q+st*s[:N]; k+=st*s[N]
        if abs(s).max()<1e-12: break
    return q,k,J,fu,fv,v
q,k,J,fu,fv,v=solve(om,q,k); print("k %.13f wavelength %.8f  max mode-128 %.1e"%(k,2*np.pi/k,abs(np.fft.fft(q)/N)[110:140].max()))
ref=D1@q; q0=q.copy(); J[N,:N]=ref
kp=solve(om+1e-4,q,k)[1]; km=solve(om-1e-4,q,k)[1]; print("dk/domega %.6f group velocity %.6f"%((kp-km)/2e-4,2e-4/(kp-km)))
# far field orders by polynomial matching: unknown U_j,a_j with the same bordered matrix
A=[k]; U=[q]; Nmax=5
def coefF(j,U,A):   # coefficient of r^-j of D^2U+DU/r+U''/r^2+om U'+f(U,KU)
    g=lambda L,i: L[i] if 0<=i<len(L) else 0*L[0]
    V=lambda j,X: (-(j-1)*g(X,j-1) if j>=1 else 0*q)+sum(g(A,i)*(D1@g(X,j-i)) for i in range(j+1))
    Vl=[V(i,U) for i in range(j+1)]; r=(-(j-1)*Vl[j-1] if j>=1 else 0*q)+sum(g(A,i)*(D1@Vl[j-i]) for i in range(j+1))+(Vl[j-1] if j>=1 else 0)+(D2@U[j-2] if j>=2 else 0)+om*D1@g(U,j)
    W=[g(U,i)-(K@g(U,i)+(b_ if i==0 else 0))/a_ for i in range(j+1)]; T=[g(U,i)-sum(g(U,l)*g(U,i-l) for l in range(i+1)) for i in range(j+1)]; return r+sum(T[i]*W[j-i] for i in range(j+1))/e_
for j in range(1,Nmax+1):
    rr=coefF(j,U+[0*q],A+[0.]); s=np.linalg.solve(J,-np.r_[rr,0.]); U.append(s[:N]); A.append(s[N])
print("a_j",["%.8f"%x for x in A])
# operators in Fourier, |m|<=M in, |m|<=Mo out
M,Mo=40,100; mi=np.arange(-M,M+1); mo=np.arange(-Mo,Mo+1); ki=1/(1-1j*om*mi); inn=abs(mo)<=M; di=1j*mi; do=1j*mo
FT=lambda x: (np.fft.fft(x)/N); vec=lambda x: FT(x)[mo%N]
g=lambda L,i: L[i] if 0<=i<len(L) else 0*L[0]
W=[U[i]-(K@U[i]+(b_ if i==0 else 0))/a_ for i in range(Nmax+1)]; T=[U[i]-sum(U[l]*U[i-l] for l in range(i+1)) for i in range(Nmax+1)]
FU=[(sum(((1. if i==0 else 0.)-2*U[i])*W[j-i] for i in range(j+1))+T[j])/e_ for j in range(4)]; FV=[-T[j]/(a_*e_) for j in range(4)]
def mul(x): c=FT(x); i=mo[:,None]-mi[None]; return np.where(abs(i)<N//2,c[i%N],0)
P=[mul(FU[j])+mul(FV[j])*ki for j in range(4)]; Ph=[do*vec(U[j]) for j in range(Nmax+1)]     # Phi_j
B0=P[0][inn]+np.diag((k*di)**2+om*di); Us,sv,Vh=np.linalg.svd(B0); n=Ph[0][inn]; e=Us[:,-1].conj(); e=e/(e@(2*k*di*n)); print("singular values",sv[-2:],"|e| %.4f"%np.linalg.norm(e),"|B0 Q'| %.1e"%np.linalg.norm(B0@n))
a2=[sum(A[i]*A[j-i] for i in range(j+1)) for j in range(4)]; ng=np.linalg.norm
def sym(mu):
    # solve B(mu) x = g - b m_s e.g directly for mu != 0 (own route: no bordering), refined; residual returned
    B=B0+np.diag(2*mu*k*di+mu*mu); ms=1/(1-mu*mu); b=2*k*di*n+mu*n; S=np.eye(len(mi))-np.outer(b,e)*ms; R=np.linalg.solve(B,S); re=ng(B@R-S,2); out=[]
    # act: z=r^0[R g] + Phi phi ; phi'=ms e.g ; L applied order by order
    DR=(mu+k*di)[:,None]*R
    for j in range(3):
        Y=P[j]@R; lo=np.zeros_like(Y); 
        if j==0: lo[inn]=(DR*0)+((mu+k*di)**2+om*di)[:,None]*R
        if j==1: lo[inn]=(2*A[1]*di*(mu+k*di)+(mu+k*di))[:,None]*R                 # D^2: 2 a1 d D0 ; D/r: D0 ; a' starts at r^-2
        if j==2: lo[inn]=(2*A[2]*di*(mu+k*di)+A[1]**2*di**2-A[1]*di+A[1]*di+di**2)[:,None]*R
        DP=sum(A[i]*do*Ph[j-i] for i in range(j+1))+(-(j-1)*Ph[j-1] if j>=1 else 0)   # (D Phi)_j
        neu=2*DP+(Ph[j-1] if j>=1 else 0)+mu*Ph[j]; Y=Y+lo+np.outer(neu,e)*ms
        if j==0: Y[inn]-=np.eye(len(mi))
        out+= [ng(Y[inn],2),ng(Y[~inn],2)]
    return out+[ng(R,2),ng(DR,2),re]
best=np.zeros(9)
for re in (-.08,1e-6):
    b_l=np.zeros(9)
    for xi in np.r_[np.arange(0,3,.1),np.arange(3,45,.5)]: b_l=np.maximum(b_l,sym(re+1j*(xi if xi or re<-.01 else 1e-3)))
    print("Re mu=%g: T0lo %.1e T0hi %.4f T1lo %.3f T1hi %.4f T2lo %.2f T2hi %.4f |R| %.4f |DR| %.4f  residual of the solve %.1e"%((re,)+tuple(b_l))); best=np.maximum(best,b_l)
c=1.0102e-2; r_=np.linspace(60,100,40001); t=(r_-60)/40; chi=3*t*t-2*t**3; x1,x2=[(chi/r_**j).max() for j in (1,2)]
print("max chi/r %.5f chi/r^2 %.3e ; q_T about %.4f  (%.0f s)"%(x1,x2,np.hypot(best[0]+x1*best[2]+x2*best[4],best[1]+x1*best[3]+x2*best[5]),time.time()-t0))


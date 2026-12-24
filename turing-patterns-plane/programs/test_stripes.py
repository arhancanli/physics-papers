# floating-point test, stripes, 4th order finite differences on n points (own Newton from own start), all eigenvalues
import numpy as np
c,d,S,a=.6,1.07,301.,16.
def loc(u,v): w=1/(1+u*u); return u*v*w, v*w*(1-2*u*u*w), u*w
def lap(n,x):
    h=2*np.pi/n; M=np.zeros((n,n),complex); I=np.arange(n)
    for s,co in ((0,-5/2),(1,4/3),(-1,4/3),(2,-1/12),(-2,-1/12)): M[I,(I+s)%n]+=co*np.exp(1j*x*s*h)/h/h
    return M
def sol(n,k=1.):
    x=2*np.pi*np.arange(n)/n; L=lap(n,0).real*k*k; u=4.5+4*np.cos(x); v=15-3*np.cos(x); f=0
    A1=np.linalg.inv(np.eye(n)*(1+.004*c)-.004*L); A2=np.linalg.inv(np.eye(n)-.004*S*d*L)
    for t in range(8000): f=loc(u,v)[0]; u,v=A1@(u+.004*(a-4*f)),A2@(v+.004*S*(c*u-f))
    for t in range(9):
        f,A,B=loc(u,v); F=np.r_[L@u+a-c*u-4*f,d*(L@v)+c*u-f]; J=np.block([[L-np.diag(c+4*A),np.diag(-4*B)],[np.diag(c-A),d*L-np.diag(B)]]); s=np.linalg.lstsq(J,-F,rcond=1e-9)[0]; u,v=u+s[:n],v+s[n:]
    return u,v,abs(F).max()
def ev(n,u,v,x,y,k=1.):
    f,A,B=loc(u,v); K=lap(n,x)*k*k-y*y*np.eye(n); return np.linalg.eigvals(np.block([[K-np.diag(c+4*A),np.diag(-4*B)],[S*np.diag(c-A),S*(d*K-np.diag(B))]]))
P=[(.02,0),(0,.02),(.5,0),(.5,.5),(0,.5),(.25,.25),(0,1.)]; R=[]
for n in (48,64,96):
    u,v,r=sol(n); row=[ev(n,u,v,*p).real.max() for p in P]; R.append(row); print('n',n,'res %.0e u %.4f..%.4f'%(r,u.min(),u.max()),' '.join('%.6f'%x for x in row))
R=np.array(R); e=np.array([[1,n**-4.] for n in (64,96)]); X=np.linalg.solve(e,R[1:])[0]; print('extrapolated',dict(zip(P,np.round(X,6)))); print('ratios/|xi|^2 small:',X[0]/4e-4,X[1]/4e-4)
u,v,r=sol(64); m=[]
for x in np.linspace(0,.5,21):
    for y in np.linspace(0,2.5,51):
        if x+y==0: continue
        w=ev(64,u,v,x,y); i=abs(w.imag)>1e-7; m.append((w.real.max()/min(1,x*x+y*y),w.real.max(),x,y,w[i].real.max() if i.any() else -99,abs(w.imag).max()))
m=np.array(m); print('stripes: weakest ratio',m[m[:,0].argmax()][:4],' weakest growth for |xi|>=.3',max((z[1],z[2],z[3]) for z in m if np.hypot(z[2],z[3])>=.3),' complex: max real part %.3f, max |Im| %.3f'%(m[:,4].max(),m[:,5].max()))
u,v,r=sol(64,.85); print('control k=.85: along-stripe e_T', -ev(64,u,v,0,.02,.85).real.max()/4e-4)

# Data for the figure of the paper (floating point): equilibrium line, zigzag below the threshold, threshold a_c(N).   usage: python make_figure.py  (prints pgfplots coordinates)
import numpy as np
def line(N):
    x=np.linspace(-1,1,N)*N**0.56*1.2
    for _ in range(300):
        d=x[:,None]-x[None,:]; np.fill_diagonal(d,np.inf); g=x-(np.sign(d)/d**2).sum(1); H=-2/np.abs(d)**3; H[np.diag_indices(N)]=1-H.sum(1)
        s=np.linalg.solve(H,-g); t=1.
        while np.any(np.diff(x+t*s)<=0): t/=2
        x=x+t*s
        if np.abs(s).max()<1e-12: break
    return x
def threshold(N):
    x=line(N); d=np.abs(x[:,None]-x[None,:]); np.fill_diagonal(d,np.inf); L=-d**-3.; L[np.diag_indices(N)]=-L.sum(1); w,V=np.linalg.eigh(L); return x,w[-1],V[:,-1]
def energy(z,N,a):
    x,y=z[:N],z[N:]; dx=x[:,None]-x[None,:]; dy=y[:,None]-y[None,:]; r=np.hypot(dx,dy); np.fill_diagonal(r,np.inf)
    return (x@x+a*(y@y))/2+(1/r).sum()/2, np.r_[x-(dx/r**3).sum(1),a*y-(dy/r**3).sum(1)]
if __name__=='__main__':
    from scipy.optimize import minimize
    N=12; x,a,v=threshold(N); print('line N=12 a_c=%.4f'%a); print(' '.join('(%.4f,0)'%t for t in x))
    for f in (.95,.6):
        o=minimize(energy,np.r_[x,.1*v],args=(N,f*a),jac=True,method='L-BFGS-B',options=dict(maxiter=20000,ftol=1e-15,gtol=1e-10)); k=np.argsort(o.x[:N]); print('a=%.2f a_c'%f); print(' '.join('(%.4f,%.4f)'%(o.x[i],o.x[N+i]) for i in k))
    Ns=[2,3,4,5,6,7,8,9,10,12,15,20,30,40,60,80,100,150,200,300,500,700,1000]
    T=[threshold(n)[1] for n in Ns]; print('a_c(N)'); print(' '.join('(%d,%.4f)'%p for p in zip(Ns,T)))
    print('a_c ln N / N^2 at',Ns[-1],T[-1]*np.log(Ns[-1])/Ns[-1]**2)

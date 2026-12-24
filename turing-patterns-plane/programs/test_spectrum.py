# floating-point test, own discretisation 1: real-space collocation on an oblique grid (values as unknowns); 2: seven-point finite differences on the triangular grid.  usage: test_spectrum.py col N | fd N1 N2 ... | map N
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys, time, resource
a,c,d,S=16.,.6,1.07,301.
def loc(u,v):
    w=1/(1+u*u); f=u*v*w; return f, v*w*(1-2*u*u*w), u*w
# --- time stepping on one cell for an own start value (Fourier, IMEX)
def start(N,amp,stripe=False,T=60.,dt=2e-3):
    n=np.fft.fftfreq(N,1/N); I,J=np.meshgrid(n,n,indexing='ij'); q=I*I+J*J+I*J; t=2*np.pi*np.arange(N)/N; X,Y=np.meshgrid(t,t,indexing='ij')
    if stripe: q=I*I+J*J*1e6; p=np.cos(X)
    else: p=np.cos(X)+np.cos(Y)+np.cos(X-Y)
    u=16/3+amp*p; v=c*(1+(16/3)**2)*np.ones_like(u); F=np.fft.fft2; G=lambda x:np.fft.ifft2(x).real
    if stripe: v=v[:, :1]*0+v; 
    for k in range(int(T/dt)):
        f=u*v/(1+u*u); u,v=G(F(u+dt*(a-4*f))/(1+dt*(q+c))),G(F(v+dt*S*(c*u-f))/(1+dt*S*d*q))
    return u,v
def dmat(N):                                   # spectral d/dtheta matrix (N odd)
    k=np.fft.fftfreq(N,1/N); W=np.exp(1j*np.outer(2*np.pi*np.arange(N)/N,k)); return W,k
def lap_col(N,xi):                              # e^{-i xi x} Lap e^{i xi x} on values, dense, N odd
    W,k=dmat(N); Wi=W.conj().T/N; I,J=np.meshgrid(k,k,indexing='ij'); gx=I+J/2+xi[0]; gy=J*np.sqrt(3)/2+xi[1]; q=(gx**2+gy**2).ravel()
    K=np.kron(W,W); Ki=np.kron(Wi,Wi); return -(K*q)@Ki
def lap_fd(N,xi):
    h=4*np.pi/np.sqrt(3)/N; a1=2*np.pi*np.array([1,-1/np.sqrt(3)])/N; a2=2*np.pi*np.array([0,2/np.sqrt(3)])/N; id_=np.arange(N*N).reshape(N,N); R=[];C=[];V=[]
    for (p,q) in ((1,0),(0,1),(1,1)):
        for s in (1,-1): x=s*(p*a1+q*a2); assert abs(np.hypot(*x)-h)<1e-12; R.append(id_.ravel()); C.append(np.roll(np.roll(id_,-s*p,0),-s*q,1).ravel()); V.append(np.full(N*N,np.exp(1j*(xi@x))*2/(3*h*h)))
    return sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(N*N,N*N))-sp.identity(N*N)*4/(h*h)
def newton(L,u,v,sparse):
    n=len(u)
    for it in range(12):
        f,A,B=loc(u,v); F=np.r_[L@u+a-c*u-4*f,d*(L@v)+c*u-f]
        if sparse: J=sp.bmat([[L-sp.diags(c+4*A),sp.diags(-4*B)],[sp.diags(c-A),d*L-sp.diags(B)]]).tocsc()
        else: J=np.block([[L-np.diag(c+4*A),np.diag(-4*B)],[np.diag(c-A),d*L-np.diag(B)]])
        # kernel (translations): bordered by least squares via tiny regularisation in a symmetric start
        s=sl.lsqr(J,-F)[0] if False else (sl.splu((J+1e-9*sp.identity(2*n)).tocsc()).solve(-F) if sparse else np.linalg.solve(J+1e-9*np.eye(2*n),-F))
        u=u+s[:n]; v=v+s[n:]
        if abs(s).max()<1e-10: break
    return u,v,abs(F).max(),it
def eig_near(M,k=4,sig=.02,sparse=True): return sl.eigs(M,k=k,sigma=sig,return_eigenvectors=False)
mode=sys.argv[1]
r3=np.sqrt(3)
XI=[('M (1/2,0)',(.5,0.)),('K',(.5,.5/r3)),('mid (.25,.1)',(.25,.1)),('small x .02',(.02,0.)),('small y .02',(0.,.02))]
if mode=='col':
    N=int(sys.argv[2]); u,v=start(N,-1.0); L=lap_col(N,(0.,0.)).real; u,v,r,it=newton(L,u.ravel(),v.ravel(),False); np.savez('hex%d.npz'%N,u=u,v=v)
    U=np.fft.fft2(u.reshape(N,N))/N**2; print('N',N,'residual %.1e it %d u %.5f..%.5f v %.4f..%.4f c1 %.10f %.10f'%(r,it,u.min(),u.max(),v.min(),v.max(),U[1,0].real,U[1,1].real)); f,A,B=loc(u,v); del L
    for nm,xi in XI:
        K=lap_col(N,xi); n=N*N; M=np.zeros((2*n,2*n),complex); M[:n,:n]=K-np.diag(c+4*A); M[:n,n:]=np.diag(-4*B); M[n:,:n]=S*np.diag(c-A); M[n:,n:]=S*(d*K-np.diag(B)); del K
        if N<=21: w=np.linalg.eigvals(M)
        else:
            from scipy.linalg import lu_factor,lu_solve; F=lu_factor(M-.02*np.eye(2*n),overwrite_a=True); w=1/sl.eigs(sl.LinearOperator((2*n,2*n),matvec=lambda x:lu_solve(F,x),dtype=complex),k=4,return_eigenvectors=False)+.02
        w=w[np.argsort(-w.real)][:4]; q=xi[0]**2+xi[1]**2; print('%-14s'%nm,' '.join('%.7f%+.1ei'%(z.real,z.imag) for z in w),' /|xi|^2: %.5f %.5f'%(w[0].real/q,w[1].real/q),flush=True)
if mode=='fd':
    out={}
    for N in map(int,sys.argv[2:]):
        n0=33; u,v=start(n0,-1.0,T=20.); 
        def interp(x): F=np.fft.fft2(x)/n0**2; k=np.fft.fftfreq(n0,1/n0); E=np.exp(2j*np.pi*np.outer(np.arange(N)/N,k)); return (E@F@E.T).real.ravel()
        L=lap_fd(N,np.zeros(2)).real; u,v,r,it=newton(L,interp(u),interp(v),True); f,A,B=loc(u,v); row=[]
        for nm,xi in XI:
            K=lap_fd(N,np.array(xi)); M=sp.bmat([[K-sp.diags(c+4*A),sp.diags(-4*B)],[S*sp.diags(c-A),S*(d*K-sp.diags(B))]]).tocsc(); w=eig_near(M); w=np.sort(-w.real)[:2]; row+=list(-w)
        out[N]=np.array(row); print('fd N',N,'res %.1e it %d u %.4f..%.4f'%(r,it,u.min(),u.max()),' '.join('%.5f'%x for x in row),flush=True)
    k=sorted(out); 
    if len(k)>2:
        A=np.array([[1,n**-2.,n**-4.] for n in k]); print('Richardson',' '.join('%.5f'%x for x in np.linalg.lstsq(A,np.array([out[n] for n in k]),rcond=None)[0][0]))
if mode=='map':                                   # all eigenvalues, coarse map of the irreducible twelfth
    N=int(sys.argv[2]); Z=np.load('hex33.npz'); F=np.fft.fft2(Z['u'].reshape(33,33))/33**2; G=np.fft.fft2(Z['v'].reshape(33,33))/33**2
    k=np.fft.fftfreq(33,1/33); E=np.exp(2j*np.pi*np.outer(np.arange(N)/N,k)); u=(E@F@E.T).real.ravel(); v=(E@G@E.T).real.ravel(); u,v,r,it=newton(lap_col(N,(0.,0.)).real,u,v,False); f,A,B=loc(u,v); n=N*N; res=[]
    for x in np.linspace(0,.5,8):
        for y in np.linspace(0,.5/r3,8):
            if y>x/r3+1e-9 or x==0: continue
            K=lap_col(N,(x,y)); M=np.zeros((2*n,2*n),complex); M[:n,:n]=K-np.diag(c+4*A); M[:n,n:]=np.diag(-4*B); M[n:,:n]=S*np.diag(c-A); M[n:,n:]=S*(d*K-np.diag(B)); w=np.linalg.eigvals(M); w=w[np.argsort(-w.real)]; j=np.argmax(abs(w.imag)); jj=abs(w.imag)>1e-6
            res.append((x,y,w[0].real,w[1].real,w[2].real,w.real[jj].max() if jj.any() else np.nan,abs(w.imag).max(),w[j].real))
    R=np.array(res); q=R[:,0]**2+R[:,1]**2; print('points',len(R),'max growth',R[:,2].max(),' lambda1/|xi|^2 from %.4f to %.4f'%((R[:,2]/q).min(),(R[:,2]/q).max())); i=np.argsort(-R[:,2]/q)
    for z in R[i[:4]]: print('weakest ratio xi=(%.4f,%.4f) %.5f %.5f %.5f'%tuple(z[:5]))
    print('third eigenvalue: max %.4f; complex pairs: largest real part %.4f, largest |Im| %.3f with real part %.3f'%(R[:,4].max(),np.nanmax(R[:,5]),R[:,6].max(),R[np.argmax(R[:,6]),7]))
print('rss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))

import numpy as np, heapq, sys
def Mm1(q): return np.where(q<1e-3,q*q/6,np.sinh(q)/np.maximum(q,1e-9)-1)
def run(A,z0,L=12.,n=121,m=5,na=96):
    h=L/(n-1);u=np.arange(n)*h;K=1+A*A
    rp=1/((u+A)**2+1);rm=1/((u-A)**2+1);R0=2/K if z0 else 0
    ps=2*np.pi*np.arange(na)/na;cs,sn=np.cos(ps),np.sin(ps)
    X,Y=np.meshgrid(np.arange(n),np.arange(n),indexing='ij');X=X.ravel();Y=Y.ravel()
    lo=np.full((n*n,na),1e-9,dtype=np.float32).astype(float);hi=np.full((n*n,na),40.)
    a1,a2,b1,b2=rp[X][:,None],rm[X][:,None],rp[Y][:,None],rm[Y][:,None]
    def H(r):
        M=Mm1(r)+1;return (a1*(np.exp(r*cs)*M-1)+a2*(np.exp(-r*cs)*M-1)+b1*(np.exp(r*sn)*M-1)+b2*(np.exp(-r*sn)*M-1)+R0*(M-1))/r
    for _ in range(38):
        mi=(lo+hi)/2;g=H(mi)>0;hi=np.where(g,mi,hi);lo=np.where(g,lo,mi)
    rho=lo.astype(np.float32)
    nb=[(i,j) for i in range(-m,m+1) for j in range(-m,m+1) if (i or j) and np.gcd(i,j)==1]
    S=np.empty((n*n,len(nb)),dtype=np.float32)
    for k,(i,j) in enumerate(nb): S[:,k]=np.maximum(0,(rho*(i*cs+j*sn)).max(1)*h)
    W=np.full(n*n,1e9);W[0]=0;done=np.zeros(n*n,bool);par=np.zeros(n*n,int);Q=[(0.,0)]
    while Q:
        w,i=heapq.heappop(Q)
        if done[i]: continue
        done[i]=True;x,y=divmod(i,n)
        for k,(a,b) in enumerate(nb):
            p,q=x+a,y+b
            if 0<=p<n and 0<=q<n:
                j=p*n+q
                if not done[j]:
                    c=w+.5*(S[i,k]+S[j,k])
                    if c<W[j]: W[j]=c;par[j]=i;heapq.heappush(Q,(c,j))
    f=W.reshape(n,n)[-1];j=int(f.argmin());i=(n-1)*n+j;mx=0
    while i: mx=max(mx,i%n*h);i=par[i]
    print(f"A={A} {'d=3, z=0' if z0 else 'd=2'} L={L}: min exit W/2={f.min()/2:.4f} at y={j*h:.2f}, max |y| on path {mx:.2f}; along axis W/2={f[0]/2:.4f}; exit on the diagonal {f[-1]/2:.4f}",flush=True)
for A in (1.,2.,4.,10.): run(A,True,12. if A<5 else 24.); 
run(2.,False)

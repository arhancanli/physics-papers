# Tests of formulas and inequalities used in the proofs, in floating point: the ladder response (3.3), the error bound in (3.2), the inequality
# |D|^2 <= int u_y^2, the zero-point inequality (Lemma 3.2) for strings of several lengths and spacings, and two false variants that must fail.
import numpy as np, math
rng=np.random.default_rng(3); bad=0
for h in (0.1,0.5,1.0):
    for n in (1,2,5,20):
        for w in np.logspace(-3,2,60):
            A=np.zeros((n,n)); b=np.zeros(n); b[0]=2/h; A[np.arange(n),np.arange(n)]=h*w*w; A[0,0]+=2/h
            for i in range(n-1): A[i,i]+=1/h; A[i+1,i+1]+=1/h; A[i,i+1]-=1/h; A[i+1,i]-=1/h
            g=2/h-b@np.linalg.solve(A,b); th=np.arccosh(1+h*h*w*w/2); gf=2/h*np.tanh(th/2)*np.tanh(n*th)
            bad+=abs(g-gf)>1e-8*max(1,g); bad+=w-g>h*w*w/4+1/(math.e*n*h)+1e-12
print("ladder response and error bound: bad =",bad); worst=0; m=60; h=0.5; n=6
for k in range(2000):                        # random broken lines u on [0,n h], m points in each cell
    z=np.arange(n*m)/(n*m); uy=sum(rng.normal()/(1+j)*np.cos(np.pi*j*z) for j in range(12)) if k%2 else rng.normal(size=n*m); dy=h/m; u=np.r_[0,np.cumsum(uy)*dy]; mid=0.5*(u[1:]+u[:-1]); xi=mid.reshape(n,m).mean(1)
    worst=max(worst,(2*(xi[0]-u[0])**2/h+((np.diff(xi))**2).sum()/h)/((uy**2).sum()*dy))
print("|D|^2 / int u_y^2, largest ratio in 2000 random strings (must be <= 1): %.4f"%worst); bad+=worst>1
M,eta,kap,h,n=1.0,0.7,1.3,1.0,3
def mats(l,dl):
    N=int(round(l/dl)); m=np.r_[M,np.full(N,eta*dl)]; A=np.zeros((N+1,N+1)); A[0,0]=kap+2*eta/dl; A[1,1]+=2*eta/dl; A[0,1]=A[1,0]=-2*eta/dl
    i=np.arange(1,N); A[i,i]+=eta/dl; A[i+1,i+1]+=eta/dl; A[i,i+1]-=eta/dl; A[i+1,i]-=eta/dl
    c=int(round(h/dl)); P=np.zeros((n+1,N+1)); P[0,0]=1; g=np.zeros((n+1,n+1)); g[0,0]=kap+2*eta/h; g[1,1]+=2*eta/h; g[0,1]=g[1,0]=-2*eta/h
    for k in range(n): P[k+1,1+k*c:1+(k+1)*c]=1/c
    for k in range(1,n): g[k,k]+=eta/h; g[k+1,k+1]+=eta/h; g[k,k+1]-=eta/h; g[k+1,k]-=eta/h
    s=1/np.sqrt(m); return A*s[:,None]*s,(P.T@g@P)*s[:,None]*s
print("length spacing | zero-point energy lost / hbar <= C_1 | <q^2>/hbar | <p^2>/hbar | zero-point sum / hbar"); con=0
for l,dl in ((4,1/8),(16,1/8),(64,1/8),(4,1/32),(16,1/32),(4,1/128)):
    A,R=mats(l,dl); w,Q=np.linalg.eigh(A); a=np.sqrt(np.clip(w,0,None)); e=np.linalg.eigvalsh(A-R); nr=np.linalg.eigvalsh(R)[-1]; C1=(n+1)*math.sqrt(nr)/2; lost=0.5*(a.sum()-np.sqrt(np.clip(e,0,None)).sum())
    bad+=not(e[0]>-1e-9*w[-1] and lost<=C1); con+=lost>C1/(n+1); print("%4g %.5f | %.4f <= %.4f | %.4f | %.4f | %.1f"%(l,dl,lost,C1,0.5*(Q[0]**2/a).sum(),0.5*(Q[0]**2*a).sum(),a.sum()/2))
print("growth of <p^2>/hbar for a spacing four times finer, expected (eta/pi) log 4 = %.4f"%(eta*math.log(4)/math.pi)); w=0
for k in range(400):
    N=30; r=rng.integers(1,4); X=rng.normal(size=(N,N))*np.logspace(-2,2,N); B=X@X.T/N; Y=rng.normal(size=(N,r))*10**rng.uniform(-2,2); R=Y@Y.T
    t=lambda Z:np.sqrt(np.clip(np.linalg.eigvalsh(Z),0,None)).sum(); w=max(w,(t(B+R)-t(B))/(r*math.sqrt(np.linalg.norm(R,2))))
print("Lemma 3.2 for random matrices, largest ratio (must be <= 1): %.4f"%w); bad+=w>1
c1=any(w0-2/0.5*np.tanh(np.arccosh(1+.125*w0*w0)/2)*np.tanh(5*np.arccosh(1+.125*w0*w0))>0.5*w0*w0/16 for w0 in np.logspace(-3,2,60)); c2=con>0
print("false variants refuted (error bound without the length term, Lemma 3.2 without the rank):",c1,c2); bad+=not(c1 and c2)
print("RESULT inequalities bad =",bad)

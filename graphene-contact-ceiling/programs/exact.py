# Strips with contacts of any period in both directions, written independently of the recursion in common.py; used by periods.py and tuned.py.
# At energy 0 the free rows between the two contact rows are eliminated exactly; a strip of any length costs one small inversion per momentum.
# d='a': current across the zigzag lines, d='b': along them. A contact is a passive matrix on all 2N atoms of the end row (column).
# TR: invariant under time reversal, NP: no potential, MP: magnetic with potential.
from common import *
from scipy.optimize import minimize
K=2*PI/3; DU=.12; UU=np.arange(-18,18,DU)+.057; rng=np.random.default_rng(20270101)
def modes(N): m=np.arange(N); return np.where(m>N/2,m-N,m)
def dirac(N,d):                                   # transverse momenta (modulo 2 pi/N) at which a Dirac point is met
    if d=='b': return [0.]
    P=2*PI/N; a,b=K%P,-K%P; return [a] if min(abs(a-b),P-abs(a-b))<1e-9 else [a,b]
def strip(N,d,k0,u,n,lim=False):                  # n free rows eliminated: matrix on A_L,B_L,A_R,B_R in momentum space, one for each u; lim: infinite length, n gives only the class
    m=modes(N); X=np.zeros((len(u),4*N,4*N),complex); i=np.arange(len(u))
    for c in range(N):
        aL,bL,aR,bR=c,N+c,2*N+c,3*N+c
        if d=='a':
            k=k0+2*PI*m[c]/N; t=1+np.exp(1j*(k+(0 if lim else u/(n*np.sqrt(3)/2)))+0*u); l=-n*np.log(-t)
            if lim: x=abs(t[0]); l=1j*l.imag+(np.sign(np.sin(k))*u if abs(x-1)<1e-9 else -300*np.sign(x-1))
            h=np.exp(np.clip(l.real,-200,200)+1j*l.imag)
            for a,b in ((aL,bL),(aR,bR)): X[i,b,a]=t; X[i,a,b]=t.conj()
            X[i,bL,aR]=h; X[i,aR,bL]=h.conj()
        else:
            q=2*PI*m[c]/N; k=q/2+(0 if lim else u*np.sqrt(3)/(n+1))+0*u; z=-np.exp(-1j*k); w=np.sqrt(z*z-4+0j); l=(z+w)/2; l=np.where(abs(l)<1,1/l,l)
            if lim and m[c]==0: l=np.exp(1j*K*np.sign(u))
            g=(n+1)*np.log(l)+(0 if not lim else abs(u) if m[c]==0 else 300); g=np.clip(g.real,0,300)+1j*g.imag; e=np.exp(-2*g); r=np.exp(-1j*k)+(1/l-l*e)/(1-e); h=(l-1/l)*np.exp(-g)/(1-e); p=np.exp(1j*q*(n+1)/2)
            for a,b in ((aL,bL),(aR,bR)): X[i,b,a]=r; X[i,a,b]=r.conj()
            X[i,bL,aR]=h*p.conj(); X[i,aR,bL]=h.conj()*p; X[i,bR,aL]=h*p; X[i,aL,bR]=h.conj()*p.conj()
    return X,np.kron(np.eye(2),np.exp(2j*PI*np.outer(np.arange(N),m)/N)/np.sqrt(N))
def trans(X,F,WL,WR,grad=False):
    D=len(F); wl,wr=H(F)@WL@F,H(F)@WR@F; Y=X.copy(); Y[:,:D,:D]+=wl; Y[:,D:,D:]+=wr; G=-inv(Y); g=G[:,:D,D:]; gl,gr=1j*(wl-H(wl)),1j*(wr-H(wr)); Q=gl@g@gr@H(g)
    if not grad: return tr2(Q),tr2(Q@Q)
    C=G[:,:,D:]@gr@H(g)@gl@G[:,:D,:]; f=lambda A:F@A.sum(0)@H(F)*DU/4; return tr2(Q),f(1j*g@gr@H(g)+C[:,:D,:D]),f(1j*H(g)@gl@g+C[:,D:,D:])
def sigma(N,d,W,n,lim=False,u=UU,du=DU):          # conductivity in units 4/pi (n+2 rows) and Fano factor
    a=b=0
    for k0,(WL,WR) in zip(dirac(N,d),W): x,y=trans(*strip(N,d,k0,u,n,lim),WL,WR); a+=x.sum(); b+=y.sum()
    return a*du/4*(1 if lim else (n+2)/n),1-b/a
def whole(N,d,k0,n,W,u):                          # control: the same strip with all its atoms
    m=modes(N); X,F=strip(N,d,k0,np.array([u]),n); L=n+2; D=2*N; A=np.zeros((D*L,D*L),complex); I=np.eye(N); s=lambda j,x:slice(D*j+x*N,D*j+x*N+N); q=2*PI*m/N
    t=np.diag((1+np.exp(1j*(k0+q+u/(n*np.sqrt(3)/2)))) if d=='a' else np.exp(-1j*(q/2+u*np.sqrt(3)/(n+1))))
    for j in range(L):
        A[s(j,1),s(j,0)]=t; A[s(j,0),s(j,1)]=H(t)
        if j<L-1:
            for x in ((1,) if d=='a' else (0,1)): A[s(j,x),s(j+1,1-x)]=I; A[s(j+1,1-x),s(j,x)]=I
    wl,wr=H(F)@W[0]@F,H(F)@W[1]@F
    if d=='b': p=np.kron(np.eye(2),np.diag(np.exp(1j*q*(n+1)/2))); wr=H(p)@wr@p
    A[:D,:D]+=wl; A[-D:,-D:]+=wr; g=inv(-A)[:D,-D:]; return abs(trans(X,F,*W)[0][0]-tr2(1j*(wl-H(wl))@g@(1j*(wr-H(wr)))@H(g)))
def one(N,cl,sym):
    D=2*N; c=lambda r:rng.normal(size=(D,r))+1j*rng.normal(size=(D,r)); B,C=c(D),c(rng.integers(max(1,N),D+1)); s=np.exp(rng.normal())
    if rng.random()<.4: B=B*.1
    if rng.random()<.3: C=np.diag(np.exp(rng.normal(0,1.5,D))).astype(complex)
    if sym: B,C=B.real,C.real
    if cl=='NP': A=np.arange(D)<N; B=B*(A[:,None]!=A); C=np.hstack([C*A[:,None],C*~A[:,None]])
    return (B+H(B))/2-.5j*s*C@H(C)
def contacts(N,d,cl):
    two=len(dirac(N,d))==2; W=[[one(N,cl,cl=='TR' and not two) for _ in 'LR']]
    return W+[[x.T for x in W[0]] if cl=='TR' else [one(N,cl,False) for _ in 'LR']] if two else W
def climb(N,d,cl,n,it,diag=0,lim=False,cap=np.inf): # largest conductivity by gradient ascent over all entries of both contacts
    D=2*N; X,F=strip(N,d,dirac(N,d)[0],UU,n,lim); re=cl=='TR' and len(dirac(N,d))==1; A=np.arange(D)<N; o=np.ones((D,D)); mb,mc=(np.eye(D),np.eye(D)) if diag else (A[:,None]!=A,A[:,None]==A) if cl=='NP' else (o,o)
    def f(x):
        x=x.reshape(2,2,2,D,D); z=x[:,:,0]+(0 if re else 1j)*x[:,:,1]; W=[(b*mb+H(b*mb))/2-.5j*(c*mc)@H(c*mc) for b,c in z]; T,*Y=trans(X,F,*W,True); g=np.zeros(x.shape)
        for e in (0,1):
            for j,v in enumerate(((Y[e]+H(Y[e]))*mb,((1j*H(Y[e])-1j*Y[e])@(z[e,1]*mc))*mc)): g[e,j,0]=v.real; g[e,j,1]=0 if re else v.imag
        return -T.sum()*DU/4,-g.ravel()
    x=np.clip(rng.normal(size=8*D*D)*np.exp(rng.normal(0,.7)),-cap,cap); v=rng.normal(size=x.size); slope=abs((f(x+1e-6*v)[0]-f(x-1e-6*v)[0])/2e-6-f(x)[1]@v)
    o=minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=it),bounds=[(-cap,cap)]*x.size); x=o.x.reshape(2,2,2,D,D); z=x[:,:,0]+(0 if re else 1j)*x[:,:,1]
    return -o.fun,slope,[(b*mb+H(b*mb))/2-.5j*(c*mc)@H(c*mc) for b,c in z]

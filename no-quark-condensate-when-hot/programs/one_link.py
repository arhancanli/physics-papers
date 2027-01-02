# One SU(3) link: constants, the inequality with the exponential price, the one-dimensional inequality behind the square-root price.
import numpy as np, math, resource, sys
import warnings; warnings.filterwarnings('ignore',category=RuntimeWarning)   # some numpy builds warn without reason in matmul and det; results are checked for nan below
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6*(1 if sys.platform=='darwin' else 1e3)
    if m>280: print('STOP memory',m); sys.exit(3)
    return m
G=math.gamma
def ck(s,k): return G(1-s)/(G(1-s/2+k)*G(1-s/2-k))
# --- part 1: C_s by direct quadrature on the torus (midpoint in variables that flatten the singularity), not by Fourier coefficients
def nodes(n,p):           # angle = pi + sign*pi*u^p : singular point th=pi is flattened
    u=(np.arange(n)+.5)/n; x=np.pi*u**p; w=p*u**(p-1)/n/2
    return np.concatenate([np.pi+x,np.pi-x]),np.concatenate([w,w]),np.concatenate([x,x])
def Cs(s,n=500):
    t,w,x=nodes(n,1/(1-s)); m=240; b=2*np.pi*(np.arange(m)+.5)/m
    f=np.abs(2*np.sin(x/2))**(-s)*w
    z1=np.exp(1j*t)[:,None]; z2=np.exp(1j*b)[None,:]; z3=1/(z1*z2)
    D=np.abs((z1-z2)*(z2-z3)*(z3-z1))**2/6; X=z1+z2+z3; P=z1**2+z2**2+z3**2
    I=lambda g:3*(f[:,None]*D*g).sum().real/m       # F is a sum of three equal terms
    e0,e1,e2,e3,e4=I(1),I(X),I(abs(X)**2),I(X*X),I(P)
    M=np.array([[e0,e1,e1],[e1,e2,e3],[e1,e3,e2]]); o=(9*e0-e2)/8; q=3/8*(e4-e3/3)
    return max(np.linalg.eigvalsh(M)[-1],o+abs(q))-2**(1-s),e0
claim={.5:2.4993,.8:6.3959,.85:8.5267,.9:12.7785}
for s,c in claim.items():
    v,_=Cs(s); print('C_%.2f quadrature %.4f  claim %.4f  difference %.1e'%(s,v,c,v-c)); assert abs(v-c)<2e-3*c
def C(s):                  # closed formula for the optimisation over s
    c=[ck(s,k) for k in range(6)]
    e0,e1,e2,e3,e4=3*c[0]+2*c[3],c[1]-c[2]+c[4],3*c[0],c[1]+c[4]+c[5],-c[1]+2*c[2]-c[4]+c[5]
    M=np.array([[e0,e1,e1],[e1,e2,e3],[e1,e3,e2]]); return max(np.linalg.eigvalsh(M)[-1],(9*e0-e2)/8+abs(3/8*(e4-e3/3)))-2**(1-s)
def gexp(N,b): return min(((3*N*C(s))**(1/s)*math.exp(7*b/s)) for s in np.arange(.3,.999,.001))
def groot(N,b): return min((9*N/(1-s))**(1/s)*195/s for s in np.arange(.5,.999,.001))*math.sqrt(1+4*b)
print('thresholds: exponential price | square-root price')
for N in (4,6,8,12,16):
    print('N_t',N,' '.join('b=%g: %.3g|%.3g'%(b,gexp(N,b),groot(N,b)) for b in (0,.25,.5,1,2,6)))
print('CONTROL gamma=1, beta=0: theta = 3 N_t C_s is smallest %.1f at N_t=4 (must be > 1: theorem silent)'%min(12*C(s) for s in np.arange(.05,.999,.01)))
peak()
# --- part 2: 1D lemma. space of trig polynomials of degree 3, weight exp(b cos)
n=40001; t=(np.arange(n)+.5)/n*2*np.pi-np.pi; E=np.exp(1j*np.outer(t,np.arange(-3,4)))
worst=0
for b in (0,1,4,16,64,256,1024,4096):
    w=np.exp(b*(np.cos(t)-1))/n*2*np.pi
    Gm=(E.conj()*w[:,None]).T@E; L=np.linalg.cholesky(Gm+1e-13*np.trace(Gm)*np.eye(7)); Y=np.linalg.solve(L,E.conj().T)
    sup=((abs(Y)**2).sum(0)*np.exp(b*(np.cos(t)-1))).max(); bound=84.5*math.sqrt(1+b); r=[]
    for s in (.5,.8,.9):
        m=0
        for t1 in np.linspace(0,np.pi,25):
            x=abs(2*np.sin((t-t1)/2)); f=np.maximum(x,np.pi/n/4)**(-s)*w
            H=(E.conj()*f[:,None]).T@E; A=np.linalg.solve(L,np.linalg.solve(L,H).conj().T); m=max(m,np.linalg.eigvalsh((A+A.conj().T)/2)[-1])
        K=(195/s)**s/(1-s)*(1+b)**(s/2); assert np.isfinite(m); r.append('%.3g/%.3g'%(m,K)); assert m<=K; worst=max(worst,m/K)
    assert sup<=bound
    print('b %5g sup G/int G %.3f bound %.1f | singular factor found/allowed s=.5,.8,.9: %s'%(b,sup,bound,' '.join(r)))
# control: degree of the polynomial grows -> bound with the constant for degree 3 must break
d=2000; print('CONTROL degree 2000: sup/int = %.1f > 84.5: %s'%((2*d+1)/(2*np.pi),(2*d+1)/(2*np.pi)>84.5))
peak()
# --- part 3: Haar sampling, 19-dim generalized eigenvalue, weights concentrated at a singular matrix
rng=np.random.default_rng(7)
def haar(n):
    Z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); Q,R=np.linalg.qr(Z); d=np.einsum('nii->ni',R); Q=Q*(d/abs(d))[:,None,:]
    return Q/np.linalg.det(Q)[:,None,None]**(1/3)
def near(n,sig,U0):        # samples U0 exp(iH), H Gaussian: importance sampling for sharp weights; density by |H|, Jacobian of exp
    T=rng.normal(size=(n,8))*sig; l=[np.array(x,complex) for x in ([[0,1,0],[1,0,0],[0,0,0]],[[0,-1j,0],[1j,0,0],[0,0,0]],[[1,0,0],[0,-1,0],[0,0,0]],[[0,0,1],[0,0,0],[1,0,0]],[[0,0,-1j],[0,0,0],[1j,0,0]],[[0,0,0],[0,0,1],[0,1,0]],[[0,0,0],[0,0,-1j],[0,1j,0]],np.diag([1,1,-2])/3**.5)]
    H=np.einsum('na,aij->nij',T,np.array(l)/2**.5); e,V=np.linalg.eigh(H); U=U0@(V*np.exp(1j*e)[:,None,:])@V.conj().transpose(0,2,1)
    J=np.ones(n)
    for i,j in ((0,1),(0,2),(1,2)): x=(e[:,i]-e[:,j])/2; J*=np.where(abs(x)<1e-9,1,np.sin(x)/np.where(abs(x)<1e-9,1,x))**2
    ok=(e[:,2]-e[:,0])<2*np.pi
    return U,J*np.exp((T**2).sum(1)/2/sig**2)*ok
def ratio(U,w,s,ph=None):   # ph: phi, if known more exactly than from the matrix
    F=np.concatenate([np.ones((len(U),1)),U.reshape(-1,9),U.conj().reshape(-1,9)],1); ph=(1/abs(np.linalg.eigvals(U)+1).min(1) if ph is None else ph)**s
    A=(F.conj()*(w*ph)[:,None]).T@F; B=(F.conj()*w[:,None]).T@F; L=np.linalg.cholesky(B); X=np.linalg.solve(L,np.linalg.solve(L,A).conj().T); return np.linalg.eigvalsh((X+X.conj().T)/2)[-1]
U=haar(30000); s=.8
def flat(n,s):
    x=np.pi*rng.random(n)**(1/(1-s))*rng.choice([-1,1],n); b=rng.random(n)*2*np.pi; z=np.stack([-np.exp(1j*x),np.exp(1j*b),-np.exp(-1j*(x+b))],1)
    a=np.maximum(np.stack([abs(x),abs(np.angle(-z[:,1])),abs(np.angle(-z[:,2]))],1),1e-300); q=((1-s)*(a/np.pi)**(-s)).mean(1)
    Dl=abs((z[:,0]-z[:,1])*(z[:,1]-z[:,2])*(z[:,2]-z[:,0]))**2/6; k=haar(n); return (k*z[:,None,:])@k.conj().transpose(0,2,1),Dl/q,1/abs(2*np.sin(a/2)).min(1)
peak()
for q in (.5,.8,.9):
    Uf,wf,pf=flat(40000,q); v=ratio(Uf,wf,q,pf); print('beta=0 flattened sampling s=%.1f: largest ratio over all p in V %.3f allowed C_s %.3f'%(q,v,C(q))); assert v<C(q)
print('beta=0 Haar s=.8: largest ratio %.3f allowed C_s %.3f'%(ratio(U,np.ones(len(U)),s),C(s)))
for nm,U0 in (('diag(-1,-1,1)',np.diag([-1,-1,1.]).astype(complex)),('center',np.exp(2j*np.pi/3)*np.eye(3)),('random',haar(1)[0])):
    o=[]
    for b in (1,4,16,64,256):
        sig=1/math.sqrt(2*b) if b>1 else .8
        Un,J=near(30000,sig*1.3,U0); w=np.exp(2*b*(np.einsum('nij,ij->n',Un,U0.conj()).real-3))*J
        r=ratio(Un,w/w.max(),s); o.append('b=%g: %.2f, /b^(s/2) %.2f'%(b,r,r/b**(s/2))); assert r<min(C(s)*math.exp(min(7*b,700)),3*(195/s)**s/(1-s)*(1+4*b)**(s/2))
    print('all six staples aligned, maximum at',nm,'|',' ; '.join(o)); peak()
# control: a weight that favours zero modes
o=[]
for ep in (1,.1,.01,.001):
    d=abs(np.linalg.det(np.eye(3)+U))**2; ph=abs(np.linalg.eigvals(U)+1).min(1)**(-.9); w=1/(ep**2+d); o.append('%.1f'%((ph*w).sum()/w.sum()))
print('CONTROL weight 1/(e^2+|det(1+h)|^2), e=1,.1,.01,.001: mean of phi^0.9 =',' '.join(o),'(must pass C_0.9 = 12.8 for small e)')
print('peak MB %.0f'%peak())

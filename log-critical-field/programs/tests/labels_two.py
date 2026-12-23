# Second set of tests, written separately, floating point: the inequality with TWO labels depending on the angles (four outcomes), 2x2 torus with double bonds (4 sites, 8 bonds).
# H_A - E(0) >= sum_s chi_s^2 G_s - (U/2) sum_i |grad f_i|^2 ; controls: price of the labels dropped; pointer costs times 0.6
import numpy as np, itertools, resource
rng=np.random.default_rng(11); J=1.; M=28; cut=4
sts=[s for s in itertools.product(range(-cut,cut+1),repeat=4) if sum(s)==0]; ix={s:i for i,s in enumerate(sts)}; S=np.array(sts); n=len(sts)
site=lambda i,j:(i%2)*2+(j%2)
bonds=[(site(i,j),site(i+1,j)) for i in range(2) for j in range(2)]+[(site(i,j),site(i,j+1)) for i in range(2) for j in range(2)]
def hop(x,y):
    T=np.zeros((n,n))
    for i,s in enumerate(sts):
        t=list(s); t[x]+=1; t[y]-=1; t=tuple(t)
        if t in ix: T[ix[t],i]=1
    return T
hops=[hop(*b) for b in bonds]
g=2*np.pi*np.arange(M)/M; T=np.meshgrid(g,g,g,indexing='ij'); th=np.stack([*T,0*T[0]],-1).reshape(-1,4); u=np.exp(1j*th)
dif=(S[:,None,:]-S[None,:,:])[:,:,:3]
def mult(F):
    c=np.fft.fftn(F.reshape(M,M,M))/M**3
    return c[dif[...,0]%M,dif[...,1]%M,dif[...,2]%M]*(np.abs(dif).max(-1)<M/2)
def sq(X): w,v=np.linalg.eigh(X); return (v*np.sqrt(np.clip(w,0,None)))@v.conj().T
def par(D,K): R=D-D@np.linalg.pinv(D+K,rcond=1e-10,hermitian=True)@D; return (R+R.conj().T)/2
def ham(U,A): return np.diag(U/2*(S**2).sum(1)).astype(complex)-J/2*sum(np.exp(-1j*a)*h+np.exp(1j*a)*h.T for a,h in zip(A,hops))
def lap(A):
    D=np.zeros((4,4),complex)
    for a,(x,y) in zip(A,bonds): D[x,x]+=1; D[y,y]+=1; D[x,y]-=np.exp(1j*a); D[y,x]-=np.exp(-1j*a)
    return D
res=dict(full=9.,noprice=9.,cheap=9.); up=-9.; cb=9.
for U in (0.5,1.5,4.):
    r=U/2/J; w0,v0=np.linalg.eigh(ham(U,np.zeros(8))); E0=w0[0]; psi=v0[:,0]
    c1=np.vdot(psi,sum(h+h.T for h in hops)@psi).real/16; cb=min(cb,1/(1+U/(16*2*J))-c1)
    for tr in range(12):
        A=[np.zeros(8),rng.normal(size=8)*.3,rng.normal(size=8)*1.,rng.uniform(-np.pi,np.pi,8)][tr%4]
        H=ham(U,A); D=lap(A); EA=np.linalg.eigvalsh(H)[0]
        up=max(up,EA-E0-c1*J*np.sum(1-np.cos(A)))
        # label 1: disorder of the block {0,1,2,3}; label 2: difference of two half blocks
        p=np.exp(1j*rng.normal(size=4)*.5); e=p/4; m=np.array([1,1,-1,-1])*p/2
        a=u@e.conj(); de=1-abs(a)**2; dde=-2*np.real(np.conj(a)[:,None]*1j*u*e.conj()[None])
        b=u@m.conj(); t=abs(b)**2; dt=2*np.real(np.conj(b)[:,None]*1j*u*m.conj()[None])
        fs=[]; pr=0
        for q,dq,mx in((de,dde,1.),(t,dt,4.)):
            al=rng.choice([2.,6.,12.])/mx**.5; x0=rng.uniform(.2,.8)*mx; f=(np.pi/2)/(1+np.exp(-al*(q-x0))); fp=al*f*(1-f/(np.pi/2)); fs.append(f); pr=pr+fp**2*(dq**2).sum(1)
        mu=rng.choice([.3,1.,3.]); k3=rng.choice([.5,1.,4.]); qq=rng.choice([0,.3,.7])
        P=[np.outer(np.array([1,1,0,0])*p/2,(np.array([1,1,0,0])*p/2).conj()),np.outer(np.array([0,0,1,1])*p/2,(np.array([0,0,1,1])*p/2).conj())]
        K1=mu/4*np.eye(4); K2=k3*(P[0]+P[1])
        F=0; Fc=0
        for s1 in(0,1):
            for s2 in(0,1):
                if s1+s2==0: continue
                W=(1-qq**2)*par(D,s1*K1+s2*K2); assert np.linalg.eigvalsh(D-W)[0]>-1e-9 and np.linalg.eigvalsh(W)[0]>-1e-9
                C=np.trace(sq(D)-sq(D-W)).real; gain=J/2*np.einsum('ti,ij,tj->t',u.conj(),W,u).real
                chi=(np.sin(fs[0])**2 if s1 else np.cos(fs[0])**2)*(np.sin(fs[1])**2 if s2 else np.cos(fs[1])**2)
                F=F+chi*(gain-J*r**.5*C); Fc=Fc+chi*(gain-.6*J*r**.5*C)
        for name,X in(('full',F-U/2*pr),('noprice',F),('cheap',Fc-U/2*pr)):
            Y=H-E0*np.eye(n)-mult(X); res[name]=min(res[name],np.linalg.eigvalsh((Y+Y.conj().T)/2)[0])
print('labels_two: dim',n,'min eig, inequality with two labels (must be >=0): %.5f | without label price: %.5f | pointer costs x0.6: %.5f'%(res['full'],res['noprice'],res['cheap']))
print('labels_two: max of E(A)-E(0)-c1*J*sum(1-cos A) (must be <=0): %.2e | min of bound(c1)-c1 (must be >=0): %.4f'%(up,cb))
ok=res['full']>=0 and res['noprice']<0 and up<1e-9 and cb>=0
print('RESULT labels_two '+('ok' if ok else 'FAILED')); raise SystemExit(0 if ok else 1)

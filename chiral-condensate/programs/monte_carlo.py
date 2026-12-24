# Metropolis with the exact determinant, SU(3), one staggered field, L^d torus, many chains at once: infrared bound, Ward identity, bond identity
# usage: python3 monte_carlo.py d L beta m chains sweeps ; sign of the L-cycles: (-1)^(L/2-1), so L=2 periodic (as a numerical illustration only) and L=4 antiperiodic
import numpy as np, sys, itertools
d,L,beta,m,chains,sweeps=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
rng=np.random.default_rng(11)
sites=list(itertools.product(range(L),repeat=d)); idx={s:i for i,s in enumerate(sites)}; V=len(sites)
par=np.array([sum(s)%2 for s in sites]); bc=(-1)**(L//2-1)
nb=np.zeros((V,d),int); eta=np.zeros((V,d)); dn=np.zeros((V,d),int)
for i,s in enumerate(sites):
    for mu in range(d):
        t=list(s); t[mu]=(t[mu]+1)%L; nb[i,mu]=idx[tuple(t)]; dn[nb[i,mu],mu]=i
        eta[i,mu]=(-1)**sum(s[:mu])*(bc if s[mu]==L-1 else 1)
def haar(n,eps=None):
    z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3))
    if eps is not None: z=np.eye(3)+eps*z
    q,r=np.linalg.qr(z); dd=np.einsum('nii->ni',r); q=q*(dd/abs(dd))[:,None,:]; return q/np.linalg.det(q)[:,None,None]**(1/3)
U=haar(chains*V*d).reshape(chains,V,d,3,3); dag=lambda a:np.conj(np.swapaxes(a,-1,-2))
def staple(U,i,mu): # list of the 2(d-1) unitary V_i with plaquette tr U V^+
    o=[]
    for nu in range(d):
        if nu==mu: continue
        a=nb[i,nu]; b=nb[i,mu]; o.append(U[:,i,nu]@U[:,a,mu]@dag(U[:,b,nu]))
        c=dn[i,nu]; e=nb[c,mu]; o.append(dag(U[:,c,nu])@U[:,c,mu]@U[:,e,nu])
    return o
D=np.zeros((chains,3*V,3*V),complex)
def put(D,i,mu,W,sg=1.0):
    j=nb[i,mu]; D[:,3*i:3*i+3,3*j:3*j+3]+=sg*eta[i,mu]*W; D[:,3*j:3*j+3,3*i:3*i+3]-=sg*eta[i,mu]*dag(W)
for i in range(V):
    for mu in range(d): put(D,i,mu,U[:,i,mu])
I=np.eye(3*V); G=np.linalg.inv(D+m*I)
ps=[np.array(k)*2*np.pi/L for k in itertools.product(range(L),repeat=d)]; X=np.array(sites); eps=1-2*par
ph=np.array([[np.exp(1j*np.dot(p,x)) for x in X] for p in ps]); E=np.array([2*np.sum(1-np.cos(p)) for p in ps])
acc=[]
def measure():
    g=G.reshape(chains,V,3,V,3); T=np.einsum('cxaxa->cx',g).real; two=-np.einsum('cxayb,cybxa->cxy',g,g).real; C=T[:,:,None]*T[:,None,:]+two
    Ss=np.einsum('px,cxy,py->cp',ph,C,ph.conj()).real/V; Cp=-(eps[:,None]*eps[None,:])*C; Sp=np.einsum('px,cxy,py->cp',ph,Cp,ph.conj()).real/V
    Xb=np.mean([C[:,i,nb[i,mu]] for i in range(V) for mu in range(d)],axis=0)
    h=np.mean([np.einsum('cab,cba->c',eta[i,mu]*U[:,i,mu],g[:,nb[i,mu],:,i,:]).real for i in range(V) for mu in range(d)],axis=0)
    P=[];tau=[]
    for i in range(0,V,max(1,V//16)):
        for mu in range(d):
            s=staple(U,i,mu); S=sum(s); tau.append((abs(S)**2).sum((1,2))/3); P.append(np.einsum('cab,cab->c',U[:,i,mu],S.conj()).real/3/len(s))
    acc.append(np.concatenate([Xb[:,None],h[:,None],T.mean(1)[:,None],np.mean(P,0)[:,None],np.mean(tau,0)[:,None],Ss,Sp],axis=1))
ok=0;tot=0
for sw in range(sweeps):
    for i in range(V):
        for mu in range(d):
            S=sum(staple(U,i,mu)); j=nb[i,mu]
            for hit in range(2):
                R=haar(chains,None if hit==0 else .35); N=R if hit==0 else R@U[:,i,mu]
                dW=eta[i,mu]*(N-U[:,i,mu]); ii=np.r_[3*i:3*i+3,3*j:3*j+3]; g=G[:,ii][:,:,ii]
                De=np.zeros((chains,6,6),complex); De[:,:3,3:]=dW; De[:,3:,:3]=-dag(dW)
                Q=np.eye(6)+De@g; r=np.linalg.det(Q).real*np.exp(beta/3*np.einsum('cab,cab->c',N-U[:,i,mu],S.conj()).real)
                a=rng.random(chains)<r; ok+=a.sum(); tot+=chains
                if a.any():
                    G[a]-=G[a][:,:,ii]@np.linalg.solve(Q[a],De[a]@G[a][:,ii]); U[a,i,mu]=N[a]
    if sw%10==9:
        D[:]=0
        for i in range(V):
            for mu in range(d): put(D,i,mu,U[:,i,mu])
        G=np.linalg.inv(D+m*I)
    if sw>=sweeps//4: measure()
A=np.array(acc).mean(0); M=A.mean(0); err=A.std(0)/np.sqrt(chains) if chains>1 else np.array(acc)[:,0].std(0)/np.sqrt(len(acc)/4)
n=len(ps); Ss,Sp=M[5:5+n],M[5+n:]; es,ep=err[5:5+n],err[5+n:]; q=E>1e-9
print("d%d L%d beta %.2f m %.2f acc %.2f | X %.4f(%.4f) h %.4f identity (3-m<M>)/2d %.4f | <M> %.4f plaq %.4f tau %.3f(%.3f)"%(d,L,beta,m,ok/tot,M[0],err[0],M[1],(3-m*M[2])/(2*d),M[2],M[3],M[4],err[4]))
print("   max S_sigma E/3 = %.3f(%.3f)  max S_pion E/3 = %.3f(%.3f)  (bound 1) ; Ward S_pi(0) %.3f <M>/m %.3f"%(max(Ss[q]*E[q]/3),es[q][np.argmax(Ss[q]*E[q])]*E[q][np.argmax(Ss[q]*E[q])]/3,max(Sp[q]*E[q]/3),ep[q][np.argmax(Sp[q]*E[q])]*E[q][np.argmax(Sp[q]*E[q])]/3,Sp[~q][0],M[2]/m))
z=max(np.max(Ss[q]*E[q]/3-3*es[q]*E[q]/3),np.max(Sp[q]*E[q]/3-3*ep[q]*E[q]/3)); print("RESULT Monte Carlo","PASS" if z<=1 and abs(M[1]-(3-m*M[2])/(2*d))<1e-6 and abs(Sp[~q][0]-M[2]/m)<1e-6*M[2]/m else "FAIL")

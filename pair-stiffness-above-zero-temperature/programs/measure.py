# Section 6: weak measurements one after the other, three spins, operators that do not commute. Mean entropy of the states after the outcomes, moments, energy.
from common import *
rng=np.random.default_rng(3); S=splus(1); sm=[site(S,x,3).T for x in range(3)]; H=-sum(sm[x].T@sm[(x+1)%3]+sm[(x+1)%3].T@sm[x] for x in range(3))+.3*site(np.diag([1.,-1]),0,3)
e,U=np.linalg.eigh(H); beta=1.5; p=np.exp(-beta*e); rho=(U*p/p.sum())@U.T
X=[sm[0]+sm[0].T+.5*(sm[1]+sm[1].T)@site(np.diag([1.,-1]),2,3),-1j*(sm[0]-sm[0].T),-1j*(sm[1]-sm[1].T)]
z=np.linspace(-7.5,7.5,31); dz=z[1]-z[0]; gs=lambda y:np.exp(-y*y/2)/np.sqrt(2*np.pi)
def kraus(x,d): a,V=np.linalg.eigh(x); return np.array([(V*np.sqrt(gs(y-np.sqrt(d)*a)))@V.conj().T for y in z])*np.sqrt(dz)
def ent(R): q=np.clip(np.linalg.eigvalsh(R),1e-300,None); return -(q*np.log(q)).sum(-1)
S0=ent(rho); res=[]
for d in (.04,.01):
    K=[kraus(x,d) for x in X]; R=rho[None].astype(complex); rec=[np.zeros(1)]*0
    for j,k in enumerate(K):
        R=np.einsum('zab,nbc,zcd->nzad',k,R,k,optimize=True).reshape(-1,8,8); rec=[np.repeat(r,31) for r in rec]+[np.tile(z,len(R)//31)]
    w=np.trace(R,axis1=1,axis2=2).real; mean=R.sum(0); ok=w>1e-14; Sm=(w[ok]*ent(R[ok]/w[ok][:,None,None])).sum()
    bound=.5*sum(np.log(1+d*np.linalg.norm(x,2)**2) for x in X); res.append(S0-Sm)
    check(abs(w.sum()-1)<1e-9 and 0<=S0-Sm<=bound,"strength %.2f: entropy lost in the mean over the outcomes %.5f <= bound on the information %.5f"%(d,S0-Sm,bound))
    check(ent(mean)>=S0,"strength %.2f: entropy of the mean state rises by %.5f (this is another number and is not used)"%(d,ent(mean)-S0))
    m=max(abs((w*rec[i]*rec[j]).sum()/d-np.trace(rho@(X[i]@X[j]+X[j]@X[i])).real/2) for i,j in ((0,1),(0,2),(1,2))); check(1e-6<m<8*d,"strength %.2f: products of outcomes give the symmetrised correlations (one of them is %.3f) up to %.5f"%(d,np.trace(rho@X[1]@X[2]).real,m))
    dE=np.trace(mean@H).real-np.trace(rho@H).real; check(abs(dE)<6*d,"strength %.2f: energy changes by %.4f"%(d,dE))
check(res[0]>1e-3,"control, must fail: 'the mean entropy does not fall' is false, it falls by %.5f"%res[0])
end()

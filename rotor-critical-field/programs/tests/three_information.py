# mutual information of a matrix pointer; two rotors on an 11-point grid each (exact finite system), Monte Carlo over z
import os; os.environ["OMP_NUM_THREADS"]="2"
import numpy as np
rng=np.random.default_rng(5); M=11; n=np.arange(M)-M//2; th=2*np.pi*np.arange(M)/M
Fo=np.exp(1j*np.outer(th,n))/np.sqrt(M); n2=Fo@np.diag(n**2)@Fo.conj().T; I=np.eye(M)
a,b=np.meshgrid(th,th,indexing="ij"); a=a.ravel();b=b.ravel(); u=np.exp(1j*np.array([a,b]))
ent=lambda p:-(p[p>1e-300]*np.log(p[p>1e-300])).sum(); out=[]
for it in range(40):
    U,T=rng.choice([.3,1,3]),rng.choice([.05,.2,1.]); H=U/2*(np.kron(n2,I)+np.kron(I,n2))-np.diag(np.cos(a-b-rng.uniform(0,6))+rng.uniform(0,1)*np.cos(a-1))
    e,v=np.linalg.eigh(H); p=np.exp(-(e-e[0])/T);p/=p.sum(); rho=(v*p)@v.conj().T; q=np.diag(rho).real; q=q/q.sum(); C=(u*q)@u.conj().T
    TT=(rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)))*rng.choice([.2,1,2]); G=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)); S=G@G.conj().T+.05*np.eye(2); L=np.linalg.cholesky(S); Si=np.linalg.inv(S)
    acc=[]
    for s in range(250):
        j=rng.choice(M*M,p=q); z=TT@u[:,j]+L@(rng.normal(size=2)+1j*rng.normal(size=2))/np.sqrt(2)
        w=z[:,None]-TT@u; x=np.einsum("ij,ik,kj->j",w.conj(),Si,w).real; chi=np.exp(-(x-x.min())/2); r=chi[:,None]*rho*chi[None]; ev=np.linalg.eigvalsh(r); acc.append(ent(ev/ev.sum()))
    acc=np.array(acc); info=ent(p)-acc.mean(); err=acc.std()/np.sqrt(len(acc)); K=Si@TT@C@TT.conj().T; ld=np.log(np.linalg.det(np.eye(2)+K).real)
    out.append((info/ld,(info-3*err)/ld,ld/np.trace(K).real,info))
o=np.array(out); print("info/logdet max %.3f, with -3 sigma %.3f; logdet/trace max %.3f; info range %.3f..%.3f"%(o[:,0].max(),o[:,1].max(),o[:,2].max(),o[:,3].min(),o[:,3].max()))
print("RESULT info violation:",bool((o[:,1]>1).any()))

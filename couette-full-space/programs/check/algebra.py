"""Test of the count with several stored pairs on random small systems. H = R^n (L2 = identity), V norm = x^T K x. A random with known spectrum; stored pairs = perturbed right/left eigenvectors; checks: the determinant identity,
the bound |e Theta| <= E, 'number of eigenvalues in Re z <= delta = number of m_i < delta', with one stored pair OUTSIDE the half plane; complex z."""
import numpy as np;rng=np.random.default_rng(5);bad=0;worst=0.;used=0;cnts={}
for T in range(400):
    n=14;m=rng.integers(1,4);lam=np.sort(np.r_[rng.uniform(-8,.5,1),0.,rng.uniform(1.4,2.6,1),rng.uniform(4,30,n-3)]);X=np.eye(n)+.15*rng.standard_normal((n,n));A=X@np.diag(lam)@np.linalg.inv(X);de=1.;o=np.argsort(lam)[:m];eps=10**rng.uniform(-6,-2.3)
    P=X[:,o].T.copy();Q=np.linalg.inv(X)[o].copy();P/=np.linalg.norm(P,axis=1)[:,None];Q/=np.linalg.norm(Q,axis=1)[:,None];P+=eps*rng.standard_normal(P.shape);Q+=eps*rng.standard_normal(Q.shape);mu=lam[o]+eps*rng.standard_normal(m);G=P@Q.T;th=25/np.abs(np.diag(G))*np.sign(np.diag(G));Q*=np.sign(np.diag(G))[:,None];G=P@Q.T;th=abs(th)
    # (Av,w)=w.A v ; A~ v = A v + sum th (v,psi) phi
    At=A+sum(t*np.outer(p,q) for t,p,q in zip(th,P,Q));R=np.array([A@p-u*p for p,u in zip(P,mu)]);Rp=np.array([A.T@q-u*q for q,u in zip(Q,mu)])
    sup=0.;I=np.eye(n);Th=np.diag(th)
    for z in [de+1j*y for y in np.r_[-np.geomspace(1e-2,1e3,25),0,np.geomspace(1e-2,1e3,25)]]+[complex(a,b) for a,b in zip(rng.uniform(-60,1,30),rng.uniform(-60,60,30))]:
        W=np.linalg.inv(At-z*I);sup=max(sup,np.linalg.norm(W,2));Xj=(W@R.T).T;e=Xj@Q.T;M=(W@P.T).T@Q.T;N=np.diag(mu-z)+G@Th;L=np.linalg.det(N)*np.linalg.det(np.eye(m)-M@Th);r=np.linalg.det(np.diag(mu)-z*np.eye(m)+e@Th);bad+=abs(L-r)>1e-7*(1+abs(r))
        f=np.linalg.det(A-z*I)/np.linalg.det(At-z*I)-np.linalg.det(np.eye(m)-M@Th);bad+=abs(f)>1e-6;S=R@Q.T-Xj@Rp.T;bad+=np.linalg.norm(e@(np.diag(mu-z)+Th@G)-S)>1e-8*(1+np.linalg.norm(S))
    off=np.linalg.norm(G-np.diag(np.diag(G)));den=min(np.diag(G)+(mu-de)/th)-off
    if den<=0: continue
    E=np.sqrt(((abs(R@Q.T)+np.outer(np.linalg.norm(R,axis=1),np.linalg.norm(Rp,axis=1))*sup)**2).sum())/den
    if not all(E<abs(mu-de)): continue
    if np.linalg.eigvals(At).real.min()<=de: continue        # hypothesis of the theorem: no spectrum of A~ in the half plane
    ev=np.linalg.eigvals(A);ins=ev[ev.real<=de];used+=1;bad+=len(ins)!=(mu<de).sum();bad+=any(min(abs(z-mu))>E for z in ins);k=(int(m),int((mu<de).sum()));cnts[k]=cnts.get(k,0)+1;worst=max([worst]+[min(abs(z-mu))/E for z in ins])
print('RESULT algebra: failures',bad,'; cases where the count applied',used,'(pairs, number inside):',cnts,'; largest distance/E %.3f'%worst)

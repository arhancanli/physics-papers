# b3: anharmonic one-electron atom (1D, soft Coulomb, asymmetric) in the 3D dipole field, completed square; energy shift of the lowest one-photon level
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, itertools
from scipy.integrate import quad
h=0.25; n=240; x=h*(np.arange(n)-(n-1)/2); d=np.arange(n)[:,None]-np.arange(n)[None]
with np.errstate(divide='ignore',invalid='ignore'): T=np.where(d==0,np.pi**2/3,2*np.where(d%2==0,1.,-1.)/d**2)/h**2
H=T+np.diag(-1.5/np.sqrt((x-0.3)**2+1)-0.6/np.sqrt((x+1.2)**2+1)); E,U=np.linalg.eigh(H); p=U[:,0]
Q=np.eye(n)-np.outer(p,p); R=U[:,1:]@np.diag(1/(E[1:]-E[0]))@U[:,1:].T
b=[p]; seeds=[R@(x*p),Q@(x*p),R@R@(x*p)]; seeds+= [R@(x*(R@(x*p)))]
for s in seeds:
    for q in b: s=s-q*(q@s)
    for q in b: s=s-q*(q@s)
    b.append(s/np.linalg.norm(s))
B=np.array(b).T; Te=B.T@H@B-E[0]*np.eye(5); De=B.T@(x[:,None]*B); De-=De[0,0]*np.eye(5)
te,ue=np.linalg.eigh(Te); De=ue.T@De@ue; m=5
M=lambda w:2*sum(De[j,0]**2*te[j]/(te[j]**2-w*w) for j in range(1,m))
Mfull=2*(x*p)@R@(x*p)
print('B1: E0 %.5f, continuum at 0, e1 = %.4f; M(0): basis of 5 %.6f, full grid %.6f'%(E[0],E[1]-E[0],M(0),Mfull))
Lam=1.5; K=lambda k:np.exp(-k*k/Lam**2)/(2*np.pi**2)
def ops(nm,N):
    st=[s for q in range(N+1) for s in itertools.combinations_with_replacement(range(nm),q)]; ix={s:i for i,s in enumerate(st)}
    return st,ix
def shift(w,g,N,nu=6):
    ed=1.5*w*(6/(1.5*w))**(np.arange(nu+1)/nu); cells=[(w/2,1.5*w)]+list(zip(ed[:-1],ed[1:]))
    ks=[w]; l2=[g*g*(4*np.pi/3)*K(w)*w*w]          # lambda_n^2 = G_n^2 g^2 ; G^2=(4pi/3) kappa^2 k dk ; field E=k*A -> (a+lambda D), lambda=g G
    for a,bb in cells[1:]:
        w0=quad(lambda k:K(k)*k**3,a,bb)[0]; w1=quad(lambda k:K(k)*k**2,a,bb)[0]; ks.append(w0/w1); l2.append(g*g*(4*np.pi/3)*w0/(w0/w1)**2)
    ks=np.array(ks); lam=np.sqrt(np.array(l2))
    st,ix=ops(nu,N); S=len(st); Hu=np.diag([sum(ks[1+j] for j in s) for s in st]).astype(float); X=np.zeros((S,S))
    for i,s in enumerate(st):
        if len(s)<N:
            for j in range(nu):
                t=tuple(sorted(s+(j,))); X[ix[t],i]=X[i,ix[t]]=np.sqrt(t.count(j))*ks[1+j]*lam[1+j]
    a=np.diag(np.sqrt(np.arange(1,N+1)),1); nw=N+1; Iw=np.eye(nw); Iu=np.eye(S)
    el=np.diag(te)+np.sum(ks*lam**2)*De@De
    Ht=np.kron(np.kron(el,Iw),Iu)+np.kron(np.kron(np.eye(m),w*np.diag(np.arange(nw))),Iu)+np.kron(np.kron(np.eye(m),Iw),Hu)
    Ht+=np.kron(np.kron(De,w*lam[0]*(a+a.T)),Iu)+np.kron(np.kron(De,Iw),X)
    e=np.linalg.eigvalsh(Ht); return e[1]-e[0]-w, lam[0]**2, e
ws=np.geomspace(0.012,0.12,6); csv=open(os.path.join(OUT,'anharmonic.csv'),'w'); csv.write('g,w,dressed_over_free,M(w),M(0)\n')
print('B2: dressed polarisability = -(shift)/(w^2 lam_1^2) relative to M(w); cross-section/(6pi)=(pi shift/w^2)^2; slope over the decade .012-.12')
for g in (0.05,0.1,0.3,0.6):
    for N in (2,3):
        r=[];s=[]
        for w in ws:
            de,l1,e=shift(w,g,N); r.append(-de/(w*w*l1)/M(w)); s.append((np.pi*de/w**2)**2*np.exp(2*w*w/Lam**2))
        if N==3:
            for w,q in zip(ws,r): csv.write('%g,%.6e,%.8f,%.8f,%.8f\n'%(g,w,q,M(w),M(0)))
        print('  g=%.2f N<=%d ratio %s  slope(all) %.3f slope(lowest 3) %.4f'%(g,N,' '.join('%.5f'%q for q in r),np.polyfit(np.log(ws),np.log(s),1)[0],np.polyfit(np.log(ws[:3]),np.log(s[:3]),1)[0]))
    rss()
csv.close(); print('  factor from M(w) alone: (M(.12)/M(.012))^2 = %.4f'%((M(.12)/M(.012))**2)); print('rss %.0f MB'%rss())

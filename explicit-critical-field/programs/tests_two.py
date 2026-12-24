# Lemma 4.1 (reference inequality) with kappa=m^2(1-m^2), and the rate of energy increase of a slow measurement with a general matrix Gamma. Rings of 5 and 6 sites (coordination 2: 12 -> 4).
import numpy as np
rng=np.random.default_rng(3);res=[]
def sys_(n):
    dim=2**n;st=np.arange(dim);S=[]
    for i in range(n):
        M=np.zeros((dim,dim));m=(st>>i)&1==1;M[st[m]^(1<<i),st[m]]=1;S.append(M)
    return S,sum(s.T@s for s in S)
def ham(S,N,A,mu):
    n=len(S);H=-mu*N+0j
    for i in range(n):
        T=np.exp(1j*A[i])*S[i].T@S[(i+1)%n];H=H-T-T.conj().T
    return H
w1=9;w1c=9;wr=9;wrc=9
for n in (5,6):
    S,N=sys_(n);dim=len(N);Num=np.diag(N)
    for mu in (-.9,-.3,.4):
        H0=ham(S,N,np.zeros(n),mu).real;e,U=np.linalg.eigh(H0);E=e[0];psi=U[:,0];k=int(round(psi@(Num*psi)))
        if k in (0,n): continue
        S0=sum(S)/n**.5;pm=S0@psi;a0=pm@pm;pp=S0.T@psi;ph=pm/np.linalg.norm(pm)/2+psi/2**.5+pp/np.linalg.norm(pp)/2
        m=ph@(S[0]@ph);er=ph@(H0@ph)-E;ms=min(m,.7);assert ms<=m and abs(ph@ph-1)<1e-9 and er<=(4+abs(mu))/(4*(min(a0,pp@pp)))+1e-9
        for t in range(12):
            A=rng.uniform(-3,3,n)*rng.choice([0,.3,1]);HA=ham(S,N,A,mu)
            def f(kap):   # minimise w(HA)-E+er-kap|Dv|^2 over pure states by the self-consistent linearisation
                x=rng.normal(size=dim)+1j*rng.normal(size=dim);x/=np.linalg.norm(x)
                for it in range(60):
                    v=np.array([x.conj()@(s@x) for s in S]);D=[v[i]-np.exp(1j*A[i])*v[(i+1)%n] for i in range(n)]
                    K=HA-kap*sum((D[i].conjugate()*(S[i]-np.exp(1j*A[i])*S[(i+1)%n])+D[i]*(S[i]-np.exp(1j*A[i])*S[(i+1)%n]).conj().T) for i in range(n))
                    x=np.linalg.eigh(K)[1][:,0]
                v=np.array([x.conj()@(s@x) for s in S]);D=[v[i]-np.exp(1j*A[i])*v[(i+1)%n] for i in range(n)]
                return (x.conj()@(HA@x)).real-E+er-kap*sum(abs(d)**2 for d in D)
            w1=min(w1,f(ms**2*(1-ms**2)));w1c=min(w1c,f(1.5)-er)
            R=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));G=R@R.conj().T
            if t%3==0: u=np.exp(1j*np.cumsum(rng.uniform(-3,3,n)));G=np.outer(u,u.conj())
            O=np.zeros_like(HA)
            for x in range(n):
                for y in range(n):
                    c=lambda a,b:a@b-b@a
                    O=O-.25*G[x,y]*(c(S[y],c(S[x].T,HA))+c(S[x].T,c(S[y],HA)))
            top=np.linalg.eigvalsh((O+O.conj().T)/2)[-1];tr=np.trace(G).real;wr=min(wr,(.5*(4+abs(mu))*tr-top)/tr);wrc=min(wrc,(.5*(1+abs(mu))*tr-top)/tr)
for nm,v,g in (('reference inequality, min margin',w1,w1>-1e-9),('control: constant 1.5 and no error term',w1c,not w1c>-1e-9),('energy rate <= (4+|mu|)/2 tr Gamma, min margin',wr,wr>-1e-9),('control: (1+|mu|)/2',wrc,not wrc>-1e-9)):
    print(nm,'%.4g'%v,'as expected' if g else 'PROBLEM')

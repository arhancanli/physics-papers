# second-S, 30 Dec 2026, 16:3x: M and l EXACTLY invariant under (a) the rotation by pi and (b) the exchange of the two layers (0,j) <-> (j,0); A_k^T = A_tr(k), so by (b)
# Z -> sum mu V Z V^T is self-adjoint, which the proof of the Lemma uses (D self-adjoint). cert.check compares only (a); before this file (b) held only up to the rounding of the diagonalisation.
import numpy as np
from cert import flipwords
def wordinfo(nl):                       # charge, number of half spins, exchange of the layers, rotation by pi with signs
    q=np.zeros(1,int); h=np.zeros(1,int); tr=np.zeros(1,int)
    for _ in range(nl): q=(q[:,None]+np.array([0,0,-1,1,1,-1])[None]).ravel(); h=(h[:,None]+np.array([0,0,1,1,1,1])[None]).ravel(); tr=(tr[:,None]*6+np.array([0,1,4,5,2,3])[None]).ravel()
    Pw,sP=flipwords(nl); return q,h,tr,Pw,sP
def exact(M,l,nl,eps):                  # M = sum mu v v^T with blocks of charge and parity, exactly invariant under rotation by pi (F) and exchange of the layers (tr)
    q,h,tr,Pw,sP=wordinfo(nl); N=len(q)
    def fl(x): y=np.empty_like(x); y[Pw]=sP*x; return y
    J=lambda x: fl(x[tr])               # keeps the charge; J^2 = +1 for an even, -1 for an odd number of half spins
    l=np.where((q!=0)|(h%2==1),0,l); l=(l+l[tr])/2; l=(l+fl(l))/2; l[abs(l)<1e-12*abs(l).max()]=0
    F=np.zeros((N,N)); F[Pw,np.arange(N)]=sP; M0=M; M=(M+M[np.ix_(tr,tr)])/2; M=(M+F@M@F.T)/2; lost=max(abs(M-M0).max(),abs(M[(q[:,None]!=q[None])|(h[:,None]%2!=h[None]%2)]).max(initial=0)); mu=[];v=[];qq=[]; eye=np.eye(N); Jm=np.array([J(eye[i]) for i in range(N)]).T
    def add(e,ys,q0): mu.extend([max(float(e),0.)]*len(ys)); v.extend(ys); qq.extend(q0)
    for q0 in range(0,nl+1):
        for p in (0,1):
            I=np.where((q==q0)&(h%2==p))[0]
            if len(I)==0: continue
            m=M[np.ix_(I,I)]+eps*np.eye(len(I)); j=Jm[np.ix_(I,I)]
            if q0>0 and p==1:           # complex structure: e_a <-> 1, J e_a <-> i
                rep=[];used=set()
                for a in range(len(I)):
                    b=int(np.nonzero(j[:,a])[0][0])
                    if a not in used: rep.append((a,b,j[b,a])); used|={a,b}
                a=np.array([x[0] for x in rep]); b=np.array([x[1] for x in rep]); s=np.array([x[2] for x in rep]); assert 2*len(a)==len(I)
                Hc=m[np.ix_(a,a)]+1j*s[:,None]*m[np.ix_(b,a)]; e,z=np.linalg.eigh((Hc+Hc.conj().T)/2)
                for i in range(len(a)): y=np.zeros(N); y[I[a]]=z[:,i].real; y[I[b]]=s*z[:,i].imag; w=J(y); add(e[i],[y,w,fl(y),fl(w)],[q0,q0,-q0,-q0])
            elif q0>0:
                e,w=np.linalg.eigh((j+j.T)/2)
                for sg in (1,-1):
                    B=w[:,abs(e-sg)<1e-9]
                    if B.shape[1]==0: continue
                    e1,w1=np.linalg.eigh(B.T@m@B); w1=B@w1
                    for i in range(len(e1)): y=np.zeros(N); y[I]=w1[:,i]; y=(y+sg*J(y))/2; add(e1[i],[y,fl(y)],[q0,-q0])
            else:
                f=F[np.ix_(I,I)]; T=eye[tr][np.ix_(I,I)]; e,w=np.linalg.eigh((f+f.T)/2+3*(T+T.T)/2)
                for sf in (1,-1):
                    for st in (1,-1):
                        B=w[:,abs(e-sf-3*st)<1e-9]
                        if B.shape[1]==0: continue
                        e1,w1=np.linalg.eigh(B.T@m@B); w1=B@w1
                        for i in range(len(e1)): y=np.zeros(N); y[I]=w1[:,i]; y=(y+sf*fl(y))/2; y=(y+st*y[tr])/2; add(e1[i],[y],[0])
    mu=np.array(mu); v=np.array(v).T; assert v.shape[1]==N; return mu,v,l,np.array(qq),lost,abs((v*mu)@v.T-M-eps*np.eye(N)).max()
def selfadjoint(c,nl):                  # (C4)
    q,h,tr,Pw,sP=wordinfo(nl); mu,v,l=c['mu'],c['v'],c['l']; assert (l[tr]==l).all(),'l not invariant under the exchange of the layers'; vt=v[tr]; free=set(range(len(mu)))
    for i in range(len(mu)):
        j=next((j for j in free if mu[j]==mu[i] and ((v[:,j]==vt[:,i]).all() or (v[:,j]==-vt[:,i]).all())),None); assert j is not None,'M not invariant under the exchange of the layers'; free.discard(j)
    return True

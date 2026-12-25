# b5: molecule with two electronic states and one vibration, photons as modes: Raman line positions and strengths by time evolution
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
nv=7; wv=0.1; Ee=0.85; dis=1.6
A=np.diag(np.sqrt(np.arange(1,40)),1); FC=np.linalg.matrix_power(np.eye(40),1)
import scipy.linalg as la
FC=la.expm(dis/np.sqrt(2)*(A.T-A))[:nv,:nv]
em=np.concatenate([wv*np.arange(nv),Ee+wv*np.arange(nv)]); Dm=np.zeros((2*nv,2*nv)); Dm[:nv,nv:]=FC; Dm[nv:,:nv]=FC.T; ne=2*nv
dk=0.005; k=0.34+dk*np.arange(66); nm=len(k)
pairs=[(i,j) for i in range(nm) for j in range(i,nm)]; ix={q:1+nm+t for t,q in enumerate(pairs)}; S=1+nm+len(pairs)
v=k**1.5*np.exp(-k**2/4)*np.sqrt(dk)
rows=[];cols=[];vals=[]
for i in range(nm): rows.append(1+i);cols.append(0);vals.append(v[i])
for (i,j),t in ix.items():
    if i==j: rows.append(t);cols.append(1+i);vals.append(np.sqrt(2)*v[i])
    else: rows+= [t,t];cols+=[1+i,1+j];vals+=[v[j],v[i]]
X=sp.csr_matrix((vals,(rows,cols)),shape=(S,S)); X=X+X.T
Ef=np.concatenate([[0],k,[k[i]+k[j] for i,j in pairs]]); H0=(em[:,None]+Ef[None]).ravel(); V=sp.kron(sp.csr_matrix(Dm),X,format='csr')
w0=0.6; s=0.012; t0=220.0; f=np.exp(-(k-w0)**2/(4*s*s)); f/=np.linalg.norm(f)
def Mn(nn,kk):                      # Kramers-Heisenberg tensor of Theorem C
    return sum(Dm[nn,m]*Dm[m,0]*(1/(em[m]-em[0]-kk)+1/(em[m]-em[nn]+kk)) for m in range(ne) if Dm[nn,m]*Dm[m,0]!=0)
vc=lambda q:q**1.5*np.exp(-q**2/4); fc=lambda q:np.exp(-(q-w0)**2/(4*s*s))/np.sqrt(np.sum(np.exp(-(k-w0)**2/(2*s*s))))/np.sqrt(dk)
print('D: vibration quantum %.2f, photon %.2f; dimension %d'%(wv,w0,ne*S))
for g in (0.05,0.1):
    H=sp.diags(H0)+g*V; H=H.tocsr(); e0=np.zeros(ne*S); e0[0]=1
    E,U=sl.eigsh(H,k=1,which='SA',v0=e0,tol=1e-12); Phi=U[:,0]*np.sign(U[0,0]); P=Phi.reshape(ne,S)
    psi=np.zeros((ne,S),complex)     # a*(f_{-t0}) Phi
    c=f*np.exp(1j*k*t0)
    psi[:,1:1+nm]+=np.outer(P[:,0],c)
    for (i,j),t in ix.items(): psi[:,t]+= np.sqrt(2)*c[i]*P[:,1+i] if i==j else c[i]*P[:,1+j]+c[j]*P[:,1+i]
    y=psi.ravel(); y/=np.linalg.norm(y); lo,hi=-0.5,em[-1]+2*k[-1]+0.5; a=(hi-lo)/2; b=(hi+lo)/2; T=2*t0
    from scipy.special import jv
    nt=int(a*T+60); T0=y; T1=(H@y-b*y)/a; out=jv(0,a*T)*T0+2*(-1j)*jv(1,a*T)*T1
    for q in range(2,nt):
        T2=2*(H@T1-b*T1)/a-T0; out+=2*(-1j)**q*jv(q,a*T)*T2; T0,T1=T1,T2
    out*=np.exp(-1j*b*T); o=out.reshape(ne,S)[:,1:1+nm]; print(' g=%.2f norm %.8f E=%.7f'%(g,np.linalg.norm(out),E[0]))
    for nn in range(1,3):
        p=np.abs(o[nn])**2; h=np.array([2*np.pi*g*g*vc(q)*Mn(nn,q+em[nn])*vc(q+em[nn])*fc(q+em[nn]) for q in k])**2*dk
        tot=p.sum() if nn<3 else p.sum()
        print('   line n=%d: mean k\' %.4f (formula line: %.4f; w-n*wv = %.4f)  P/g^4 %.5f formula %.5f'%(nn,(p*k).sum()/tot,(h*k).sum()/h.sum(),w0-em[nn],tot/g**4,h.sum()/g**4))
    ph=np.exp(-1j*(E[0]+k)*T)*c; ph/=np.linalg.norm(ph); o0=o[0]-np.vdot(ph,o[0])*ph
    h0=np.array([2*np.pi*g*g*vc(q)**2*Mn(0,q)*fc(q) for q in k])*np.sqrt(dk); hp=h0-(f@h0)*f
    print('   elastic, part orthogonal to the free wave: %.5f g^4, formula %.5f; ground state, k>%.2f: before %.2e after %.2e'%((np.abs(o0)**2).sum()/g**4,(hp@hp)/g**4,w0+.06,(f[k>w0+.06]**2).sum(),(np.abs(o[0][k>w0+.06])**2).sum())); rss()
print('rss %.0f MB'%rss())

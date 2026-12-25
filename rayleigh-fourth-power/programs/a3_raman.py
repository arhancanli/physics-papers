# (elastic line: with at most two photons the energy of the virtual cloud differs by O(g^4) when a real photon is present; over the time 120 this gives an error O(g^2) in the ratio)
# a3 (motion in time): photon packet on a four-level model atom, up to two photons in 60 modes; elastic and inelastic (Raman) light against the formula of Theorem C (one-channel form)
#  h_n(k') = 2 pi i g^2 G(k')k' M_n(k) G(k)k f(k), k = k'+T_n,  M_n(w) = sum_m D_nm D_m0/(T_m-w) + D_nm D_m0/(T_m+w-T_n)
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np
T=np.array([0,0.5,1.4,2.2]); D=np.array([[.1,1,.7,.3],[1,-.2,.8,.5],[.7,.8,.1,.9],[.3,.5,.9,0]]); nl=4
dl=0.04; ks=dl*np.arange(1,61); nm=len(ks); Gt=np.sqrt(2/(3*np.pi)*ks)*np.exp(-ks**2/8); lam=-1j*ks*Gt*np.sqrt(dl)      # linear part -i a^*(kG)D + h.c.
D2=D@D; gam=np.sum(ks*Gt**2)*dl; r2=np.sqrt(2)
def H0(s): return [T*s[0],(T[:,None]+ks)*s[1],(T[:,None,None]+ks[:,None]+ks)*s[2]]
def cre(h,s): o=np.einsum('i,nj->nij',h,s[1]); return [0*s[0],np.outer(s[0],h),(o+o.transpose(0,2,1))/r2]
def ann(h,s): return [s[1]@h.conj(),r2*np.einsum('i,nij->nj',h.conj(),s[2]),0*s[2]]
def W(g,s):
    x=[a+b for a,b in zip(cre(lam,s),ann(lam,s))]; return [g*np.tensordot(D,a,1)+g*g*gam*np.tensordot(D2,b,1) for a,b in zip(x,s)]
nrm=lambda s: np.sqrt(sum(np.sum(np.abs(a)**2) for a in s))
def Mn(n,w): return sum(D[n,m]*D[m,0]*(1/(T[m]-w)+1/(T[m]+w-T[n])) for m in range(nl))
k0,sw,t0=0.95,0.05,60.; f=np.exp(-(ks-k0)**2/(4*sw*sw)); N=np.linalg.norm(f); f=f/N
for g in (0.0125,0.025,0.05,0.1):
    p=[np.eye(nl)[0]+0j,np.zeros((nl,nm),complex),np.zeros((nl,nm,nm),complex)]; E=0.
    for _ in range(60):                                                                          # ground state by the resolvent iteration
        w=W(g,p); E=w[0][0].real; d0=E-T; d0[0]=1; q=[w[0]/d0,w[1]/(E-T[:,None]-ks),w[2]/(E-T[:,None,None]-ks[:,None]-ks)]; q[0][0]=1; p=q
    n0=nrm(p); p=[a/n0 for a in p]; h=[a+b-E*c for a,b,c in zip(H0(p),W(g,p),p)]; res=nrm(h)
    psi=cre(f*np.exp(1j*ks*t0),p); free=cre(f*np.exp(-1j*ks*t0),p); dt=0.1
    for _ in range(int(round(2*t0/dt))):
        v=psi; out=[a.copy() for a in psi]
        for n in range(1,11): v=[(-1j*dt/n)*(a+b-E*c) for a,b,c in zip(H0(v),W(g,v),v)]; out=[a+b for a,b in zip(out,v)]
        psi=out
    R=[(a-b)/g**2 for a,b in zip(psi,free)]; one=np.abs(R[1])**2; txt=[]
    for n in (0,1):
        kk=ks+T[n]+1e-9; h=2*np.pi*Gt*ks*Mn(n,kk)*np.sqrt(2/(3*np.pi)*kk)*np.exp(-kk**2/8)*kk*np.where(np.abs(kk-k0)<0.4,np.exp(-(kk-k0)**2/(4*sw*sw)),0)/N; h=np.where(np.abs(kk-k0)<0.4,h,0); a=np.abs(h)**2
        txt.append("n=%d: P/g^4 %.4f formula %.4f; mean k' %.3f formula %.3f"%(n,one[n].sum(),a.sum(),one[n]@ks/one[n].sum(),a@ks/a.sum()))
    print('g=%.2f (residual %.0e) '%(g,res)+' | '.join(txt)+' | all the rest %.4f'%(nrm(R)**2-one[0].sum()-one[1].sum()),flush=True)
print('MB',rss())

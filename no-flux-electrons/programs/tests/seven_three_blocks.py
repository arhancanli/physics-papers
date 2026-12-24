# Lemma A.4 on an open chain of three blocks (II), 2^18 states: the dressed ground state without expansion in lambda, broken pairs against the bounds.
import sys, numpy as np
sys.argv=[sys.argv[0]]
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import seven_constants as C
m=C; d=64; E=m.E; ap=m.ap; Es=E[:,None,None]+E[None,:,None]+E[None,None,:]
inv01=np.where(E[:,None]+E[None,:]>1e-9,1/np.maximum(E[:,None]+E[None,:],1e-9),0); isk=m.isk.astype(float)
def y(b,v):   # y_b v = -k_b^-1 T_b P_b v
    if b==0: r=ap(0,v*isk[:,None,None,None]*isk[None,:,None,None]); return -r*inv01[:,:,None,None]
    r=ap(1,v*isk[None,:,None,None]*isk[None,None,:,None]); return -r*inv01[None,:,:,None]
def yt(b,v):
    if b==0: r=ap(0,-v*inv01[:,:,None,None]); return r*isk[:,None,None,None]*isk[None,:,None,None]
    r=ap(1,-v*inv01[None,:,:,None]); return r*isk[None,:,None,None]*isk[None,None,:,None]
Wd=lambda v:sum(y(b,v)-yt(b,v) for b in(0,1))
from scipy.sparse.linalg import LinearOperator
ker=m.ker; P=[(i,j,k) for i in ker for j in ker for k in ker if sum(m.NN[q] for q in(i,j,k))in(8,)]   # one f_+ , two f_-
for lam in(1e-4,1e-3):
    T=lambda v:ap(0,v)+ap(1,v); pk=np.zeros((d,d,d,len(P)))
    for q,(i,j,k) in enumerate(P): pk[i,j,k,q]=1
    prj=lambda v:v-np.einsum('abcq,qm->abcm',pk,np.einsum('abcq,abcm->qm',pk,v)); ax=0
    TP=prj(T(pk)); En=0; X=np.zeros_like(TP); pre=np.where(Es>1e-9,1/np.maximum(Es,1e-9),0)[...,None]
    for it in range(3):
        X=np.zeros_like(TP); 
        for _ in range(60):  # Jacobi/Neumann series in lambda, converges fast
            Xn=prj(pre*(TP-lam*prj(T(X))+En*X)); dx=abs(Xn-X).max(); X=Xn
            if dx<1e-13: break
        H=-lam**2*np.einsum('abcq,abcm->qm',TP,X); w,v=np.linalg.eigh((H+H.T)/2); En=w[0]
    psi=(pk-lam*X)@v[:,:1]; psi/=np.linalg.norm(psi); t=psi.copy(); term=psi.copy()
    for n in range(1,12): term=-lam*Wd(term)/n; t=t+term
    o=m.odd; e=m.PE; f=lambda *ix:np.linalg.norm(t[np.ix_(*ix,[0])]); al=np.ones(d,bool)
    print('lam %.0e E/lam^2 %.4f |O psi~|/lam^2: end %.2f middle %.2f; |E psi~|/lam^2: end %.2f middle %.2f; |O O psi~|/lam^2 ends %.2f; undressed |O|/lam %.2f'%(lam,En/lam**2,f(o,al,al)/lam**2,f(al,o,al)/lam**2,f(e,al,al)/lam**2,f(al,e,al)/lam**2,f(o,al,o)/lam**2,np.linalg.norm(psi[np.ix_(o,al,al,[0])])/lam),flush=True)
print('    bounds of Lemma A.4 at 1e-4 divided by lam^2: r_o 7078, r_e 29455, r_oo 998')
print('RESULT seven_three_blocks done')

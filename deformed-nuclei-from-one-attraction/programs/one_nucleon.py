#!/usr/bin/env python3
"""A = 5 and 15: all orbitals of the single nucleon (hole) have the same first-order energy, and the p_1/2 state has a ROUND density.
Second-order mean-field energy P = sum |<a|W|i>|^2/(N_a-N_i) for three states; P = const + cx x + cy y, x = tr G_sp^2, y = tr G_sp G_sp^T."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import numpy as np, math, itertools, sys
NQ=int(sys.argv[1]) if len(sys.argv)>1 else 9
xg,wg=np.polynomial.hermite.hermgauss(2*NQ+6)
def h(z):
    H=[np.ones_like(z),math.sqrt(2)*z]
    for n in range(2,NQ+1): H.append(math.sqrt(2/n)*z*H[-1]-math.sqrt((n-1)/n)*H[-2])
    return np.array(H)
def tab(lam):
    s=1/math.sqrt(1+2*lam); X,R=np.meshgrid(xg,xg*s,indexing='ij'); x=(X+R)/math.sqrt(2); y=(X-R)/math.sqrt(2); w=np.outer(wg,wg)/math.pi*s
    hx,hy=h(x),h(y)      # <a b|v|c d> with b,c,d in {0,1}
    return np.einsum('axr,bxr,cxr,dxr,xr->abcd',hx,hy[:2],hx[:2],hy[:2],w,optimize=True)
orb=[o for N in range(NQ+1) for o in itertools.product(range(N,-1,-1),repeat=3) if sum(o)==N]; O=np.array(orb); q=O.sum(1)
def run(lam):
    t=tab(lam); L=O[:4]
    V=1.
    for k in range(3): V=V*t[np.ix_(O[:,k],L[:,k],L[:,k],L[:,k])]        # <a b|v|c d>, b,c,d in s,x,y,z
    def P(psi,hole):       # psi 3x4
        psi=psi/np.linalg.norm(psi); v=np.zeros((4,4),complex); v[1:]=psi; v=v.reshape(16); core=np.diag([1.]*4+([1.]*12 if hole else [0.]*12)).astype(complex)
        G=core+(-1 if hole else 1)*np.outer(v,v.conj()); T=G.reshape(4,4,4,4); Gs=np.einsum('aibi->ab',T)
        F=np.einsum('abcd,db->ac',V,Gs)[:,None,:,None]*np.eye(4)[None,:,None,:]-np.einsum('abcd,csbt->asdt',V,T)      # <a s|W|c t>
        w,U=np.linalg.eigh(G); occ=U[:,w>.5].reshape(4,4,-1); A=np.einsum('asct,cti->asi',F,occ)
        # split by quanta of i: occupied space = s part and p part (G commutes with parity)
        tot=0; Ns=np.array([0,1,1,1])
        Gi=[np.where((Ns==k)[:,None,None,None]&(Ns==k)[None,None,:,None],T,0) for k in (0,1)]
        for k in (0,1):
            for N in range(k+2,NQ+1,2):
                f=F[q==N]; tot+=np.einsum('asct,ctdu,asdu->',f,Gi[k],f.conj()).real/(N-k)
        # check: no first-order force inside the shell
        up=np.eye(16)-G; m=F[:4].reshape(16,16); off=np.linalg.norm(up@m@G)
        return tot,off
    e=np.eye(3); real=np.zeros((3,4),complex); real[2,0]=1; circ=np.zeros((3,4),complex); circ[0,0]=1; circ[1,0]=1j
    half=np.zeros((3,4),complex); half[2,0]=1; half[0,1]=1; half[1,1]=1j          # p_1/2: z up + (x+iy) down: x=5/9, y=1/9
    tri=np.zeros((3,4),complex); tri[0,0]=tri[1,1]=tri[2,2]=1        # three species: x=y=1/3
    out=[]
    for hole in (0,1):
        r=[P(x,hole) for x in (real,circ,tri,half)]; cy=r[0][0]-r[1][0]; cxy=1.5*(r[0][0]-r[2][0]); out+= [cy,cxy,max(x[1] for x in r)]
        rng=np.random.default_rng(1); err=abs(r[3][0]-r[0][0]+(cxy-cy)*4/9+cy*8/9)
        for _ in range(3):
            z=rng.normal(size=(3,4))+1j*rng.normal(size=(3,4)); z/=np.linalg.norm(z); Gs=z@z.conj().T; x=np.trace(Gs@Gs).real; y=np.trace(Gs@Gs.T).real
            err=max(err,abs(P(z,hole)[0]-r[0][0]-(cxy-cy)*(x-1)-cy*(y-1)))
        out.append(err/abs(cy))
    G=half@half.conj().T/3; dens=np.round(G.real,6)
    return out,dens
o,d=run(1.); print("density matrix S of the p_1/2 state (round = 1/3):",d.tolist())
print(" lam    kappa |  A=5: cy     cx+cy   |  A=15: cy    cx+cy   | first-order force in the shell, misfit of the form const+cx x+cy y")
for lam in (.02,.05,.1,.2,.3,.4,.5,.7,1,1.5,2,4,8,20):
    o,_=run(lam); print(f"{lam:6.2f} {lam/(1+lam):6.3f} | {o[0]:.6e} {o[1]:.6e} | {o[4]:.6e} {o[5]:.6e} | {max(o[2],o[6]):.0e} {max(o[3],o[7]):.0e}")
print("RESULT done")

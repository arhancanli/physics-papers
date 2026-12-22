"""One flipped triangle in the field s_b=1 (so 3 vortices at its corners and 3 mismatched bonds, n=6) on L1xL2 tori of any size, star lattice, J=1.
The change of A is an antisymmetric 3x3 block V, so E'-E=-(1/4 pi) int log|det(1+iV G(w))| dw with G(w) the block of (iA-iw)^{-1} at the triangle (a momentum sum),
and Pf A'/Pf A = 1+Tr(A^{-1}V)/2. Parity rule: physical iff prod s (-1)^{3n} sgn Pf A = prod chi. Vortex-free vacua: physical in all sectors but the periodic one if n is even,
only in the periodic one if n is odd (Lemma 7.4). Unphysical defect vacua get an upper bound for one fermion by interlacing (second smallest positive level of the vortex-free field).
Usage: small_tori_lowrank.py ; control against small_tori.py (direct diagonalisation) for 5x5, 5x3, 3x3."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import small_tori as ST
def bloch(x,k1,k2):                                             # sites up(1,2,3), down(1,2,3); colour 1 up(p)-down(p-a2), 2: up(p)-down(p-a1), 3: up(p)-down(p)
    A=np.zeros((len(k1),6,6),complex)
    for o in (0,3):
        for a,b in ((0,2),(2,1),(1,0)): A[:,o+a,o+b]+=2; A[:,o+b,o+a]-=2
    for c,ph in enumerate((np.exp(-1j*k2),np.exp(-1j*k1),1+0*k1)): A[:,c,3+c]=2*x*ph; A[:,3+c,c]=-2*x*np.conj(ph)
    return A
T0=np.array([[0,-1,1],[1,0,-1],[-1,1,0]])*2.; V=-2*T0            # A_tt = T0 with rows/columns (1,2,3): A[1,3]=2, A[3,2]=2, A[2,1]=2
y,wy=np.polynomial.legendre.leggauss(400)
def torus(L1,L2,x):
    n=L1*L2; res=[]; vf=[]
    for h1,h2 in itertools.product((0,1),repeat=2):
        k1,k2=[z.ravel() for z in np.meshgrid(2*np.pi*(np.arange(L1)+h1/2)/L1,2*np.pi*(np.arange(L2)+h2/2)/L2,indexing='ij')]
        A=bloch(x,k1,k2); assert np.allclose(A[0,:3,:3],T0); e,U=np.linalg.eigh(1j*A); E=-np.abs(e).sum()/4; per=(h1,h2)==(0,0); ph=per==(n%2==1)
        lev=np.sort(np.abs(e.ravel()))[::2]; u=np.einsum('kam,kbm->kmab',U[:,:3],U[:,:3].conj()).reshape(-1,3,3)/n; e=e.ravel()
        # w = m sinh(s): resolves the scale of the smallest level
        m=max(lev[0],1e-6)/3; S=np.arcsinh(400/m); s=(y+1)/2*S; w=m*np.sinh(s); dw=wy/2*S*m*np.cosh(s)
        G=np.array([np.einsum('m,mab->ab',1/(e-1j*z),u) for z in w]); f=np.log(np.abs(np.linalg.det(np.eye(3)+1j*V@G)))
        dE=-(2*(f*dw).sum()+2*f[-1]*w[-1])/(4*np.pi)              # tail ~ 1/w^2
        Ainv=np.einsum('m,mab->ab',1j/e,u); r=1+np.trace(Ainv@V).real/2; phd=ph if r<0 else (not ph)
        vf.append(E+(0 if ph else lev[0])); res.append((E+dE+(0 if phd else lev[1]),phd,(h1,h2),lev[0]))
    b=min(res); return min(vf),b
if __name__=='__main__':
    for (L1,L2,x) in ((3,3,.1),(5,5,.1),(5,5,.2),(5,3,.5),(4,3,.2)):
        S=ST.T(L1,L2); f=np.ones(2*S.n,int); f[0]=-1; v=np.ones(S.n,int); v[[S.c(0,0),S.c(1,0),S.c(0,1)]]=-1; a,b=torus(L1,L2,x)
        E=[S.low(x,f,S.gauge(f,v,h)) for h in ST.HOL]; print('control %dx%d x=%.1f: vortex-free %.6f direct %.6f ; defect %.6f direct %.6f'%(L1,L2,x,a,ST.vacuum(S,x),b[0],min(E)),flush=True)
    for x in (.05,.1,.2,.3,.5):
        for r,Ls in (('odd, divisible by 3',(3,9,15,21,27,33,39,45,51,57,63)),('odd, not divisible by 3',(5,7,11,13,17)),('even',(4,6,8,12,18))):
            o=[]
            for L in Ls: a,b=torus(L,L,x); o.append('%d: %+.5f%s'%(L,b[0]-a,'' if b[1] else 'f'))
            print('RESULT x=%.2f LxL, L %s: E(1 flipped + 3 vortices)-E(vf) '%(x,r)+', '.join(o),flush=True)
    print('EXIT 0')

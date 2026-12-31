"""A-priori bound of the quadrature error of core2.py for EVERY cell (31 Dec 2026; claim 5.5). Gauss integration with ng nodes on a piece is exact for |I(Pu)|^2 and t*I(Pu), I(Pu) the interpolation polynomial of degree <ng: the program certifies the exact form for I(Pu) in place of Pu=Au+cu', u a polynomial of degree 13.
With A=A_K+dA, c=c_K+dc (Chebyshev parts of degree K=ng-14) I(A_K u+c_K u')=A_K u+c_K u', so |Pu-I(Pu)|<=2(eps_A|u|+eps_c|u'|)<=2(eps_A+eps_c*INV/h)|u|. eps: sum over l (Fourier index of the potentials) or maximum over the modes (diagonal parts) of the coefficients of order >K: 64 Chebyshev points a piece,
aliasing by Cauchy on the ellipse RHO=3. usage: quadbound.py SOL [NG_ONE NG_TWO] : nodes in cells of one / of several pieces; prints the largest value of 2(eps_A+eps_c INV/h)+2 t eps_B by class of n and all cells above 1e-7"""
import sys, os, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core2 import *
bg=Background(sys.argv[1]); N1,N2=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (24,24); NC=64; k=np.arange(NC); xc=np.cos(np.pi*(k+.5)/NC); DCT=np.cos(np.pi*np.outer(k,k+.5)/NC)*((2-(k==0))/NC)[:,None]; RHO=3.; LP=54; l=np.arange(-LP,LP+1)
q=np.zeros((14,14))
for i in range(14): c=Lg.legder(np.eye(14)[i]) if i else np.zeros(1); q[:len(c),i]=c*np.sqrt((2*i+1)/(2*np.arange(len(c))+1))
INV=np.linalg.norm(q,2)*(1+1e-12); res={}
def piece(p,r1,K,M,ns,t):                                   # interval [p,r1]
    h=(r1-p)/2; r=(p+r1)/2+h*xc; T=lambda F: np.abs(DCT@F.reshape(NC,-1)); a1,a2=bg.dphi(r); rh=ETA*np.minimum(1,r-1); r2=ETA*(r<2); j=np.arange(-M,M+1); PQ=np.array([bg.pots(y,LP) for y in r]); tl=lambda C: C[K+1:].sum(0)
    ma=sum((np.abs(PQ[:,i]).max(0)*np.exp(np.abs(l)*h*(RHO-1/RHO)/2*.8)).sum()*f for i,f in ((0,1.),(1,1/.9)))*RHO**2      # size on the ellipse: potential=polynomial of degree 26 times phase; the polynomial grows at most by RHO^26*(1.7) from the interval (Bernstein; the factor RHO^2 is reserve), the phase by exp(|l| Im r*sup|phase'|), |phase'|<=.8
    ma=ma*RHO**26; al=4*ma*RHO**-float(NC)/(1-1/RHO); eP,eQ=tl(T(PQ[:,0])).sum()+al,tl(T(PQ[:,1])).sum()+al; mm=max(abs(j+n).max() for n in ns); dg=max(tl(T((rh[:,None]+1j*j*a1[:,None])**2+r2[:,None]+1j*j*a2[:,None]))) if 1 else 0.; dg+=mm**2*tl(T(1/r**2+0j)).max(); ec=2*max(tl(T(rh[:,None]+1j*j*a1[:,None])))
    return 2*(eP+eQ/.9+dg+ec*INV/h)+2*t*eQ/.81+1e-12
def table(name,M,ns,fine,c0,t):
    co=Core2.__new__(Core2); cells=([(1.,1.5),(1.5,2.)] if not fine else [(1+q/4,1+(q+1)/4) for q in range(4)])+([(2+a*2/3,2+(a+1)*2/3) for a in range(61)] if not fine else [(2+q/3,2+(q+1)/3) for q in range(8)]+[(2+a*2/3,2+(a+1)*2/3) for a in range(4,61)]); w=(0.,0); v=[]
    for c,(a,b) in enumerate(cells):
        if c<c0: continue
        cut=np.r_[a,[y for y in bg.nod if a+1e-9<y<b-1e-9],b]; ng=N1 if len(cut)==2 else N2; e=max(piece(p,q_,ng-14,M,ns,t) for p,q_ in zip(cut,cut[1:])); v.append(e); w=max(w,(e,a))
    print("%-34s %d cells, nodes %d / %d a piece: largest quadrature error %.2e at r=%.2f, median %.1e"%(name,len(v),N1,N2,*w,np.median(v)),flush=True); res[name]=w[0]; return w[0]
o=[table("n=0..47, M=32",32,(0,47),False,0,.45),table("n=48..95, M=32",32,(48,95),True,0,.45),table("n=96..139, M=32, r>=13",32,(96,139),False,18,.45),table("counting n=0, M=52",52,(0,),False,0,0.),table("counting n=1, M=58",58,(1,),False,0,0.)]
print("|u'|<=%.1f/h |u| for degree 13; disk: exact (degree at most 2(|m|+24+88)+1<=2 nd-1)"%INV); print("RESULT quadbound: largest %.2e (allowed 3e-6: DPOT 1.7e-5 + this <= 2e-5): %s"%(max(o),"PASS" if max(o)<3e-6 else "FAIL"))

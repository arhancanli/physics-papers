"""Program A. Rigorous lower bounds on the defect energies eps_P(x), x=J'/J in [x0,x1], J=1, for the 4 folded patterns.
 e = -(1/4) avg_k Tr|h(k)| per cell.  Everything below is a bound, not an estimate:
 UPPER bound of avg_k Tr|h_P|: Tr|.| is convex, so on a k-square it is <= the mean over the 4 corners of the bilinear interpolant,
   and |h-interpolant| costs <= (d^2/8)(F1^2+F2^2)*2|v| in trace norm per bond with cell offset F (d = grid step).
 LOWER bound for the uniform pattern, linear in x: Tr|h| >= Re Tr(hW) for a contraction W; h averaged exactly over the k-square
   (each phase picks up sinc factors); W = sgn of the matrix at the square's centre, divided by (1+eta), eta bounding ||W^2-1||.
 COUPLING: e_P(x) is concave in x (minimum of linear functions), so on [a,b] it lies above its chord; the uniform bound is linear.
 ROUNDING: h = V D V* + R with computed V,D; Tr|h| <= ||V||^2 sum|D| + sqrt(N)||R||_F; matrix products carry the standard
   a-priori error (n+4) u |A||B| (u=2^-53, factor 4 for complex), added to every norm."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sys, json
from star_patterns import build,edges
U=2.0**-53
def split(s,chi,flip):            # h(k)=H0(k)+x H1(k): entry lists of the two parts, from the builder of star_patterns with J,J'=(1,0),(0,1)
    h,N,D=build(s,chi,flip,1.,1.); f=dict(zip(h.__code__.co_freevars,[c.cell_contents for c in h.__closure__]))
    R,C,V,F=f['R'],f['Cc'],f['V'],f['F']; intra=(R//3==C//3); return R,C,V,F,intra,N,D
def mats(R,C,V,F,N,K):
    A=np.zeros((len(K),N,N),complex); ph=np.exp(1j*(K@F.T)); 
    for b in range(len(R)): A[:,R[b],C[b]]+=V[b]*ph[:,b]; A[:,C[b],R[b]]-=V[b]*ph[:,b].conj()
    return 1j*A
def fro(A): return np.sqrt((np.abs(A)**2).sum((-2,-1)))*(1+1e-12)
def tr_upper(H):                   # rigorous upper bounds of Tr|H| for a stack of hermitian matrices
    N=H.shape[-1]; w,V=np.linalg.eigh(H); Vh=V.conj().swapaxes(1,2); g=4*(N+4)*U
    nV=fro(V); VD=V*w[:,None,:]; R=H-VD@Vh; r=fro(R)+g*fro(VD)*nV+4*U*fro(H)
    G=Vh@V-np.eye(N); eta=fro(G)+g*nV**2
    return (np.abs(w).sum(1)*(1+eta)+np.sqrt(N)*r)*(1+1e-12)
def upper(P,x,n):
    R,C,V,F,intra,N,D=P; v=np.where(intra,V,V*x); d=2*np.pi/n; tot=0
    ks=[(i,j) for i in range(n//2+1) for j in range(n)]; wt=np.array([1. if i in(0,n//2) else 2. for i,j in ks]); K=np.array(ks)*d
    for a in range(0,len(K),128): tot+=(tr_upper(mats(R,C,v,F,N,K[a:a+128]))*wt[a:a+128]).sum()
    return (tot/n**2+d*d/8*(2*np.abs(v)*(F**2).sum(1)).sum())*(1+1e-10)/D/2      # per triangle
def uniform_lower(x,n):            # returns (c0,c1): avg Tr|h_unif(x')| per triangle >= c0+c1 x' for every x'>0
    E=[(a,(a+1)%3,1,(0,0),0) for a in range(3)]+[(3+a,3+(a+1)%3,1,(0,0),0) for a in range(3)]
    for a,nb in enumerate(((0,-1),(0,0),(-1,0))): e=edges(0,0,0)[a]; E.append((a,3+edges(*nb,1).index(e),1,nb,1))
    d=2*np.pi/n; k=(np.arange(n)+.5)*d; K=np.array([(a,b) for a in k for b in k]); sc=lambda F:np.prod([np.sin(f*d/2)/(f*d/2) if f else 1. for f in F])
    def part(p,avg):
        A=np.zeros((len(K),6,6),complex)
        for i,j,v,F,q in E:
            if q==p: z=2*v*np.exp(1j*(K@np.array(F)))*(sc(F) if avg else 1); A[:,i,j]+=z; A[:,j,i]-=z.conj()
        return 1j*A
    w,V=np.linalg.eigh(part(0,0)+x*part(1,0)); W=(V*np.sign(w)[:,None,:])@V.conj().swapaxes(1,2); W=(W+W.conj().swapaxes(1,2))/2
    eta=fro(W@W-np.eye(6))+60*U*fro(W)**2; W=W/np.sqrt(1+eta)[:,None,None]
    c=[np.einsum('kij,kji->k',part(p,1),W).real.mean()/2 for p in (0,1)]; return c[0]-1e-11,c[1]-1e-11
c=lambda i,j,d:(3*i+1,3*j+1) if d==0 else (3*i+2,3*j+2)
PATS={"corner":(2,{c(0,0,0):-1},set(),48),"centre":(2,{c(0,0,1):-1},set(),48),"twocorners":(2,{c(0,0,0):-1,c(1,0,0):-1},set(),48),"vortex":(3,{},{(2,1)},32)}
if __name__=="__main__":
    x0,x1,m=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); sel=sys.argv[4].split(',') if len(sys.argv)>4 else list(PATS)
    X=np.linspace(x0,x1,m+1); lin=[uniform_lower((X[i]+X[i+1])/2,240) for i in range(m)]
    for name in sel:
        s,ch,fl,n=PATS[name]; P=split(s,ch,fl); up=[upper(P,x,n) for x in X]; q=s*s; best=9; rows=[]
        for i in range(m):     # chord of e_P (upper bound on trace at both ends) against the uniform line
            lo=min((lin[i][0]+lin[i][1]*X[i+j]-up[i+j])/4*q for j in(0,1)); rows.append(lo)
        # monotone rounding: eps is per chamber (s^2 triangles)
        print(name,"certified eps_P >= %.5f on [%.3f,%.3f], %d pieces; per piece:"%(min(rows),x0,x1,m)," ".join("%.4f"%r for r in rows),flush=True)

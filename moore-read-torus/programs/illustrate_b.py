"""Library, written separately from illustrate_a.py: lowest Landau level on ANY torus (oblique, twisted), symmetric gauge, magnetic length 1.
Orthonormal basis from the Gram matrix of periodised coherent states (no theta functions, no Landau orbitals); momentum = eigenvalue of t_{w1/Nphi}."""
import numpy as np, math, itertools
from collections import defaultdict
class Torus:
    def __init__(s,w1,w2,N,tw=(0.,0.)):
        area=(np.conj(w1)*w2).imag; assert abs(area-2*np.pi*N)<1e-9*N, area
        s.w1,s.w2,s.N,s.tw=w1,w2,N,tw
        r=range(-4,5); k=max(4,int(math.ceil((2*abs(w2)+13)/abs(w1)))); G=[(m,n) for m in range(-k,k+1) for n in r]
        s.g=np.array([m*w1+n*w2 for m,n in G]); s.c=np.array([(-1)**(N*m*n)*np.exp(-2j*np.pi*(m*tw[0]+n*tw[1])) for m,n in G])
        s.L=min(abs(x) for x in s.g if abs(x)>1e-9)
        M=int(math.ceil(1.7*math.sqrt(N)))+1; M2=max(M,int(math.ceil(1.6*abs(w2)))); pts=np.array([(a+.37)/M*w1+(b+.21)/M2*w2 for a in range(M) for b in range(M2)])
        K=s.KT(pts,pts); ev,U=np.linalg.eigh(K); assert ev[-N]>1e-6 and abs(ev[:-N]).max()<1e-9, ('rank',ev[-N-2:],N)
        s.pts=pts; s.B=U[:,-N:]/np.sqrt(ev[-N:])              # phi_a(r) = sum_i K_T(r,p_i) B_ia ; <phi_a|f> = sum_i conj(B_ia) f(p_i)
        t=s.B.conj().T@s.shifted(w1/N,pts); e,V=np.linalg.eig(t); a=np.angle(e)*N/(2*np.pi); a0=a[0]; j=np.rint(a-a0).astype(int)%N
        assert len(set(j))==N; o=np.argsort(j); V=V[:,o]; V,R=np.linalg.qr(V); s.B=s.B@V; assert abs(np.diag(s.B.conj().T@s.shifted(w1/N,pts))).min()>1-1e-7
    def KT(s,r,w):                                            # sum_g conj(chi) sign (t_g eta_w)(r)
        r=np.asarray(r).ravel()[:,None]; w=np.asarray(w).ravel()[None,:]; out=0
        for g,c in zip(s.g,s.c):
            x=r-g; out=out+c*np.exp((r*np.conj(g)-np.conj(r)*g)/4+x*np.conj(w)/2-abs(x)**2/4-abs(w)**2/4)
        return out
    def phi(s,r): return s.KT(r,s.pts)@s.B                    # values phi_a(r)
    def shifted(s,R,r): return np.exp((r*np.conj(R)-np.conj(r)*R)/4)[:,None]*s.phi(r-R)     # (t_R phi_a)(r)
    def grid(s,M,off=(0,0)): return np.array([(a+off[0])/M*s.w1+(b+off[1])/M*s.w2 for a in range(M) for b in range(M)]), s.N/M**2
    def modes(s,R,mmax,charge=1,rho=None,nth=96):             # periodised t_R e_m: coefficient vectors <phi_a|Per t_R e_m>, m<=mmax
        # t_R eta_S = sum_m e^{-|S|^2/4} (conj(S)/sqrt2)^m/sqrt(m!) t_R e_m ;  t_R t_S = exp((-R conj S + conj R S)/4) t_{R+S}
        out=np.zeros((mmax+1,s.N),complex)
        for m in range(mmax+1):
            rad=math.sqrt(2*max(m,.5)); th=2*np.pi*np.arange(nth)/nth; S=rad*np.exp(1j*th)
            ph=np.exp((-R*np.conj(S)+np.conj(R)*S)/4); v=np.conj(s.phi(R+S))*ph[:,None]       # <phi_a|Per eta_{R+S}> = conj(phi_a(R+S))
            out[m]=(np.exp(1j*m*th)[:,None]*v).mean(0)*math.exp(rad**2/4)*math.sqrt(math.factorial(m))/(rad/math.sqrt(2))**m
        return out
def shape(N,r=1.,ang=90.):                                    # |w2|/|w1| = r, angle ang
    a=math.radians(ang); w=math.sqrt(2*np.pi*N/(r*math.sin(a))); return w+0j,w*r*np.exp(1j*a)
def occf(b): return math.prod(math.factorial(b.count(x)) for x in set(b))
class ThreeBody:
    """V_T by quadrature, split by momentum; T_n = sum_t coef_t c_t/sqrt(t!)  with H = sum_n T_n^+ T_n"""
    def __init__(s,T,M=None,off=(.11,.27)):
        N=T.N; s.T,s.N=T,N; M=M or int(max(20,math.ceil(3.2*max(abs(T.w1),abs(T.w2)))))
        R,w=T.grid(M,off); P=T.phi(R); s.tr=defaultdict(list)
        for t in itertools.combinations_with_replacement(range(N),3): s.tr[sum(t)%N].append(t)
        s.modes=[]; s.ev=[]
        for J in range(N):
            tr=np.array(s.tr[J]); nm=np.array([6/math.sqrt(occf(tuple(t))) for t in s.tr[J]])/math.sqrt(6)
            A=P[:,tr[:,0]]*P[:,tr[:,1]]*P[:,tr[:,2]]*nm*math.sqrt(3*w)       # rows T_R sqrt(3w): <R|t> = (a_R^3/sqrt6) |t>
            V=A.conj().T@A; e,U=np.linalg.eigh(V); k=e>1e-9; s.ev+=list(e[k]); s.rk=k.sum()
            for x,u in zip(e[k],U[:,k].T): s.modes.append((J,np.sqrt(x)*u))       # |t_n> sqrt(v); T_n = sum conj(u_t) c_t/sqrt(t!)
    def Adag(s,Np,J0):                                        # sparse matrix, columns T_n^+|B>, |B| = Np-3, total momentum J0
        import scipy.sparse as sp
        N=s.N; ix={}; r,c,v=[],[],[]; Bs=defaultdict(list)
        for b in itertools.combinations_with_replacement(range(N),Np-3): Bs[sum(b)%N].append(b)
        lab=[]; col=0
        for n,(J,u) in enumerate(s.modes):
            for b in Bs[(J0-J)%N]:
                fb=occf(b)
                for t,x in zip(s.tr[J],u):
                    q=tuple(sorted(t+b)); r.append(ix.setdefault(q,len(ix))); c.append(col); v.append(x*math.sqrt(occf(q)/(occf(t)*fb)))
                lab.append((n,b)); col+=1
        return sp.csr_matrix((np.array(v),(r,c)),shape=(len(ix),col)),ix,lab
    def spectrum(s,Np,J0,full=False):
        A,ix,lab=s.Adag(Np,J0); dim=sum(1 for q in itertools.combinations_with_replacement(range(s.N),Np) if sum(q)%s.N==J0) if full else A.shape[0]
        G=(A.conj().T@A).toarray() if A.shape[1]<=A.shape[0] else (A@A.conj().T).toarray()
        e=np.linalg.eigvalsh(G); nz=e[e>1e-7]; gapzero=e[e<=1e-7]; return dim-len(nz),(nz[0] if len(nz) else np.inf),(abs(gapzero).max() if len(gapzero) else 0),dim

# ---- spectra ----
import sys
def spectrum(name,Np,N,r,ang,tw,sectors=None):
    w1,w2=shape(N,r,ang); T=Torus(w1,w2,N,tw); H=ThreeBody(T); z=0; g=np.inf
    for J in (range(N) if sectors is None else sectors): a,b,c,d=H.spectrum(Np,J,True); z+=a; g=min(g,b)
    print('CHECK N=%d N_phi=%d %s, shortest period %.3f%s: zero modes %d, smallest non-zero eigenvalue %.4f'%(Np,N,name,T.L,'' if sectors is None else ', momentum sectors %s'%list(sectors),z,g),flush=True); return z,g
PART=sys.argv[1]; rng=np.random.default_rng(7); bad=0; low=np.inf
if PART=='count':
    for Np in (3,4,5,6,7,8):
        for nm,r,a in (('square',1,90),('oblique',1.25,68),('hexagonal',1,60)):
            if Np>=7 and nm!='oblique': continue
            z,g=spectrum(nm,Np,Np,r,a,tuple(rng.random(2))); bad+=(z!=(3 if Np%2==0 else 1)) or g<0.5; low=min(low,g)
    for Np in (3,5,7): z,g=spectrum('oblique',Np,Np-1,1.1,75,tuple(rng.random(2))); bad+=(z!=0) or g<0.5; low=min(low,g)
if PART=='allowed':
    for nm,N,r,a in (('hexagonal',29,1,60),('square',34,1,90)):
        for Np in (3,4): z,g=spectrum(nm,Np,N,r,a,(.37,.81)); bad+=g<0.6; low=min(low,g)
if PART=='allowed5': z,g=spectrum('hexagonal',5,29,1,60,(.37,.81),[0]); bad+=g<0.6; low=min(low,g)
if PART=='thin':
    for r in (1.,3.,6.,10.,16.): z,g=spectrum('rectangular, ratio %g'%r,4,6,r,90,(.2,.7)); low=min(low,g)
    bad+=not low<0.001
print('CHECK smallest value %.3f'%low); print('RESULT illustrate_b '+PART+' '+('PASS' if bad==0 else 'FAIL'))

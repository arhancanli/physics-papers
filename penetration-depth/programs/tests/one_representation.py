# Theorem 2.6 (a): S(n)=sum w(q^n+q^(L-n)), w>=0, q in [0,1], for rotors with the charge cut raised until converged.
# Controls: models without commuting phases on a site plane (rotors cut at charge 1, spin 1/2) violate it. At the end: layer sum of the cube of the dipole kernel.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from one_common import *
from numpy.fft import fftn,ifftn
print("START",time.ctime())
def cosh_check(S,L):
    f=lambda m:S[L//2-abs(int(round(m)))]
    out=[]
    for I in (np.arange(-(L//4),L//4+1), np.arange(-L/4,L/4+.1,1.) if (L//2)%2 else np.arange(-L/4+.5,L/4,1.)):
        out.append(np.linalg.eigvalsh([[f(i+j) for j in I] for i in I])[0]/S[0])
    return min(out)
class Hop:
    def __init__(s,codes,cut,x,y):
        b=2*cut+1; nx=(codes//b**x)%b; ny=(codes//b**y)%b; ok=(nx<b-1)&(ny>0)
        s.c=np.nonzero(ok)[0].astype(np.int32); s.r=np.searchsorted(codes,codes[ok]+b**x-b**y).astype(np.int32)
    def add(s,y,v,f,g):  # y += f*M v + g*M^T v
        y[s.r]+=f*v[s.c]; y[s.c]+=g*v[s.r]
def ladder(L,U,J,cut):
    ns=2*L; c=basis(ns,cut,0); d=U/2*charge2(c,cut,ns)
    R=[Hop(c,cut,2*i,2*i+1) for i in range(L)]; B=[Hop(c,cut,2*i+k,2*((i+1)%L)+k) for i in range(L) for k in (0,1)]
    def Hm(v):
        v=v.ravel(); y=d*v
        for h in R+B: h.add(y,v,-J/2,-J/2)
        return y
    n=len(c); mem(); op=sla.LinearOperator((n,n),matvec=Hm,dtype=float)
    e,v=sla.eigsh(op,k=1,which='SA',tol=1e-13,v0=np.exp(-d/2),ncv=12); e=e[0];v=v[:,0]; w=[]
    for h in R: y=np.zeros(n); h.add(y,v,J/2,-J/2); w.append(y)
    A=sla.LinearOperator((n,n),matvec=lambda x:Hm(x)-e*x.ravel()+v*(v@x.ravel()),dtype=float)
    x,info=sla.cg(A,w[0],rtol=1e-13,maxiter=5000); S=np.array([2*(w[i]@x) for i in range(L)])
    y=np.zeros(n); R[0].add(y,v,J/2,J/2); G=v@y
    return S,G,n
bad=0
for U in (.5,1.,2.,4.,8.):
    for cut in (1,2,3):
        if cut==3 and U>2: continue
        S,G,n=ladder(4,U,1.,cut); q=cosh_check(S,4); fin=(cut==3) or (U>2 and cut==2)
        print(f"ladder 4x2 U/J={U} cut={cut} dim={n} S={np.array2string(S[:3],precision=7)} S2(S0+S2)/(2 S1^2)={S[2]*(S[0]+S[2])/(2*S[1]**2):.5f} psd={q:.2e} sum S/(J G)={S.sum()/G:.6f}"); bad+=int(fin and q<-1e-9)
        mem()
# ring of 6 and 8, slice variable = one rotor, function sin(theta): same representation
def ring(L,U,J,cut):
    c0,c1=basis(L,cut,0),basis(L,cut,1); b=2*cut+1
    def H(c):
        M=sp.diags(U/2*charge2(c,cut,L)).tocsr()
        for i in range(L): m=hop(c,cut,i,(i+1)%L); M=M-J/2*(m+m.T)
        return M
    e,v=sla.eigsh(H(c0),k=1,which='SA',tol=1e-13); e=e[0];v=v[:,0]; H1=H(c1)-e*sp.identity(len(c1)); w=[]
    for x in range(L):
        nx=(c0//b**x)%b; ok=nx<b-1; y=np.zeros(len(c1)); y[np.searchsorted(c1,c0[ok]+b**x)]=v[ok]; w.append(y)
    x,info=sla.cg(H1,w[0],rtol=1e-13,maxiter=5000); return np.array([y@x for y in w]),len(c1)
for L,cuts in ((6,(1,2,3,4)),(8,(1,2))):
    for U in (1.,4.):
        for cut in cuts:
            S,n=ring(L,U,1.,cut); q=cosh_check(S,L); print(f"ring {L} U/J={U} cut={cut} S={np.array2string(S[:L//2+1],precision=6)} psd={q:.2e}"); bad+=int(cut==max(cuts) and (cut>2 or U>2) and q<-1e-9); mem()
# control: spin 1/2 on a 6x3 torus at half filling: S(2) < 0
def spin(L,W):
    ns=L*W; site=lambda i,k:W*(i%L)+k%W
    codes=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(ns),ns//2)],np.int64); codes.sort()
    def h(x,y):
        ok=((codes>>x)&1==0)&((codes>>y)&1==1); return sp.csr_matrix((np.ones(ok.sum()),(np.searchsorted(codes,codes[ok]+(1<<x)-(1<<y)),np.nonzero(ok)[0])),shape=(len(codes),)*2)
    H=sp.csr_matrix((len(codes),)*2); js=[]
    for i in range(L):
        t=0
        for k in range(W): m=h(site(i,k),site(i,k+1)); H=H-m-m.T; t=t+(m-m.T); n=h(site(i,k),site(i+1,k)); H=H-n-n.T
        js.append(t)
    e,v=sla.eigsh(H,k=1,which='SA',tol=1e-12); e=e[0];v=v[:,0]; w=[t@v for t in js]
    A=sla.LinearOperator(H.shape,matvec=lambda x:H@x-e*x+v*(v@x)); x,info=sla.cg(A,w[0],rtol=1e-12,maxiter=4000); return np.array([2*(y@x) for y in w])/W
S=spin(6,3); print("CONTROL spin 1/2 on 6x3: S =",np.array2string(S[:4],precision=9),"S(2) negative:",bool(S[2]<-1e-7)); mem()
# layer sum of (d_2 d_2 G)^3 on a 128^3 torus: lowest order of the three-phonon term (argument of Section 9)
N=128; k=2*np.pi*np.fft.fftfreq(N); z=2-2*np.cos(k); den=z[:,None,None]+z[None,:,None]+z[None,None,:]; den[0,0,0]=1
g=ifftn(z[None,:,None]/den).real; T=(g**3).sum(axis=(1,2)); 
print("spin wave tail |sum (G_22)^3| n:",[(n,f"{T[n]:.3e}") for n in (2,4,8,12,16)],"local power",[round(float(np.log(abs(T[2*n]/T[n]))/np.log(2)),3) for n in (2,4,6,8)],"expected -7")
print("RESULT representation bad",bad,"mem MB",round(mem()),time.ctime())

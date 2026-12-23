# tests_pointer.py: written separately from tests_energy.py. (a) A literal pointer on a momentum grid (z acts by FFT, nothing averaged by hand).
# (b) Proposition 5.1 and its parts as operator inequalities, with the local noise nu. (c) Proposition 9.3 for Gibbs and other states.
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(77)
s1=np.array([[0,.5],[.5,0]],complex); s2=np.array([[0,-.5j],[.5j,0]]); s3=np.diag([.5,-.5]).astype(complex); sig=(s1,s2,s3)
def torus(Ls):
    P=list(itertools.product(*[range(L) for L in Ls])); I={p:i for i,p in enumerate(P)}; B=[]
    for p in P:
        for m,L in enumerate(Ls):
            q=list(p); q[m]=(q[m]+1)%L; B.append((I[p],I[tuple(q)]))
    return len(P),B
def emb(M,i,n): return np.kron(np.kron(np.eye(2**i),M),np.eye(2**(n-1-i)))
def modes(n,B,A):
    D=np.zeros((len(B),n),complex)
    for b,(x,y) in enumerate(B): D[b,x]+=1; D[b,y]-=np.exp(1j*A[b])
    l,u=np.linalg.eigh(D.conj().T@D); return np.maximum(l,0),u
def Ham(n,B,A,S):
    H=0
    for (x,y),a in zip(B,A):
        h=np.exp(1j*a)*(S[x][0]+1j*S[x][1])@(S[y][0]-1j*S[y][1]); H=H-h-h.conj().T
    return H
def rotc(f,kind):   # coefficient vectors of e^{iG}S^-e^{-iG} (kind 1) or of the u-average (kind 0); rotation vector omega=(-Re f, Im f, 0)
    r=np.abs(f)+1e-12; nn=np.stack([-f.real/r,f.imag/r,0*r],-1); c=np.array([1,-1j,0]); 
    if kind: a,b=np.cos(r),np.sin(r)
    else: a,b=np.sin(r)/r,(1-np.cos(r))/r
    par=(nn@c)[...,None]*nn; return a[...,None]*(c-par)+b[...,None]*np.cross(nn,np.broadcast_to(c,nn.shape))+par
# check of rotc against 2x2 matrices
from scipy.linalg import expm
f=.7-.4j; G=.5*(np.conj(f)*(s1-1j*s2)+f*(s1+1j*s2)); c=rotc(np.array([f]),1)[0]
print('rotation formula vs matrix exponential:',np.abs(expm(1j*G)@(s1-1j*s2)@expm(-1j*G)-sum(a*b for a,b in zip(c,sig))).max()<1e-12)
# (a) literal pointer
def literal(Ls,trial):
    n,B=torus(Ls); S=[[emb(M,i,n) for M in sig] for i in range(n)]; A=rng.uniform(-3,3,len(B)); l,u=modes(n,B,A); j=trial%n; uj=u[:,j]*np.exp(1j*rng.uniform(0,6))
    t=rng.uniform(.2,1); s=rng.uniform(.1,1.2); nu=(rng.normal(size=n)+1j*rng.normal(size=n))*.4; N=40; P=6.2*np.sqrt(s); p=(np.arange(N)-N//2)*2*P/N; dp=p[1]-p[0]
    pp,qq=np.meshgrid(p,p,indexing='ij'); g=np.exp(-(pp**2+qq**2)/(4*s)); g/=np.sqrt((g**2).sum()); psi=rng.normal(size=2**n)+1j*rng.normal(size=2**n); psi/=np.linalg.norm(psi)
    F=t*(pp+1j*qq)[...,None]*uj+nu   # f_x on the grid
    Psi=np.broadcast_to(psi,(N,N,2**n)).reshape((N,N)+(2,)*n).copy()
    for x in range(n):
        r=np.abs(F[...,x])+1e-300; U=np.zeros((N,N,2,2),complex); U[...,0,0]=U[...,1,1]=np.cos(r/2); X=-1j*np.sin(r/2)/r   # e^{-iG}, G=.5[[0,f],[conj f,0]] in the basis S^+=|up><down|
        U[...,0,1]=X*F[...,x]; U[...,1,0]=X*np.conj(F[...,x]); Psi=np.moveaxis(np.einsum('pqab,pqb...->pqa...',U,np.moveaxis(Psi,2+x,2)),2,2+x)
    Psi=Psi.reshape(N,N,-1)*g[...,None]; kk=2*np.pi*np.fft.fftfreq(N,dp)
    dP=np.fft.ifft(1j*kk[:,None,None]*np.fft.fft(Psi,axis=0),axis=0); dQ=np.fft.ifft(1j*kk[None,:,None]*np.fft.fft(Psi,axis=1),axis=1); zP=1j*dP-dQ
    d=sum(np.conj(uj[x])*(S[x][0]-1j*S[x][1]) for x in range(n)); dPsi=Psi@d.T
    lit=2*np.vdot(zP,dPsi).real-np.vdot(zP,zP).real
    c1,c0=rotc(F,1),rotc(F,0); val=-1/(2*s); chi=np.array([[S[x][a]@psi for a in range(3)] for x in range(n)])
    h1=np.einsum('x,pqxa,xai->pqi',np.conj(uj),c1,chi); h0=np.einsum('x,pqxa,xai->pqi',np.conj(uj),c0,chi)
    h1s=np.einsum('x,pqxa,xai->pqi',uj,c1.conj(),chi); h0s=np.einsum('x,pqxa,xai->pqi',uj,c0.conj(),chi); w=(g**2)[...,None]
    sym=lambda X,Y,Xs,Ys:.5*((w*X.conj()*Y).sum()+(w*Ys.conj()*Xs).sum()).real
    val+=2*t*sym(h0,h1,h0s,h1s)-t*t*sym(h0,h0,h0s,h0s); return lit,val
er=0
for tr in range(12):
    a,b=literal([(4,),(2,2),(3,)][tr%3],tr); er=max(er,abs(a-b))
print('(a) literal pointer = formula after dropping the terms linear in z: max difference %.1e over 12 cases (random A, complex u_j, fixed nu; last value %.5f)'%(er,a))
# (b)
class Q:
    def __init__(s,Ls):
        s.n,s.B=torus(Ls); s.S=[[emb(M,i,s.n) for M in sig] for i in range(s.n)]; s.d=len(Ls); s.I=np.eye(2**s.n)
        s.SS=np.zeros((3*s.n,3*s.n,2**s.n,2**s.n),complex) if s.n<=4 else None
    def op(s,C):  # C[xa,yb]: sum C S_xa S_yb symmetrised
        M=np.zeros_like(s.I,complex); n=s.n
        for x in range(n):
            M+=.25*np.trace(C[3*x:3*x+3,3*x:3*x+3])*s.I
            for a in range(3):
                R=np.zeros_like(M)
                for y in range(n):
                    if y!=x:
                        for b in range(3):
                            if abs(C[3*x+a,3*y+b])>1e-14: R+=C[3*x+a,3*y+b]*s.S[y][b]
                M+=s.S[x][a]@R
        return .5*(M+M.conj().T)
def run(Ls,cases,Nmc):
    q=Q(Ls); n,B,d=q.n,q.B,q.d; E0=np.linalg.eigvalsh(Ham(n,B,np.zeros(len(B)),q.S))[0]; e0=-E0/(d*n); mi=[9]*6; four=0; three=0; mb=0; best=-9; kmax=0
    for tr in range(cases):
        A=rng.uniform(-1,1,len(B))*[0,.3,3.1][tr%3]; l,u=modes(n,B,A); H=Ham(n,B,A,q.S)
        t=[np.exp(-l/rng.uniform(.5,8)),rng.uniform(.05,1,n),(np.arange(n)==rng.integers(n))*1.][(tr//3)%3]; K=np.where(t>0,rng.uniform(.02,1,n),0.); 
        KK=(u*K)@u.conj().T; ktar=[.36,.1,.02][tr%3 if tr%2 else (tr//2)%3]; fac=ktar/np.max(np.diag(KK).real); K=K*fac; KK=KK*fac; k=np.max(np.diag(KK).real); kmax=max(kmax,k)
        act=t>0; s=np.where(act,K/np.where(act,t,1)**2,0); cu=u.conj().T      # d_j=sum_x cu[j,x] S^-_x
        T11=T01=T00=0; m1=m0=0; ch=20000
        for _ in range(Nmc//ch):
            pi=(rng.normal(size=(ch,n))+1j*rng.normal(size=(ch,n)))*np.sqrt(s); nu=(rng.normal(size=(ch,n))+1j*rng.normal(size=(ch,n)))*np.sqrt(np.maximum(k-np.diag(KK).real,0))
            f=(pi*t)@u.T+nu; f=np.concatenate([f,-f,1j*f,-1j*f]); c1=rotc(f,1).reshape(len(f),-1); c0=rotc(f,0).reshape(len(f),-1)
            T11=T11+c1.conj().T@c1/len(f); T01=T01+c0.conj().T@c1/len(f); T00=T00+c0.conj().T@c0/len(f); m1=m1+c1.mean(0); m0=m0+c0.mean(0)
        r=Nmc//ch; T11/=r;T01/=r;T00/=r;m1=(m1/r).reshape(n,3);m0=(m0/r).reshape(n,3)
        # equal b0,a0 at all sites
        b0=1-(m1@np.array([1,1j,0])/2).real; a0=1-(m0@np.array([1,1j,0])/2).real; mb=max(mb,np.ptp(b0)/k,np.ptp(a0)/k); assert b0.max()<=k/2*1.02 and a0.max()<=k/6*1.02
        W3=lambda M:np.kron(M,np.ones((3,3)))
        hop=np.zeros((n,n),complex)
        for b,(x,y) in enumerate(B): hop[x,y]-=np.exp(1j*A[b]); hop[y,x]-=np.exp(-1j*A[b])
        UHU=q.op(W3(hop)*T11); cc=np.tile(np.array([1,-1j,0]),n); T=np.outer(cc.conj(),cc)
        M=lambda g:(u*g)@cu             # sum_j g_j conj(c_jx) c_jy with d_j^* d_j -> u_j(x) conj(u_j(y))
        R2=2*q.op(W3(M(l*t))*T01)-q.op(W3(M(l*t*t))*T00); mx=np.max(l*t)
        gain=(1-4*k/3)*q.op(W3(M(l*t*(2-t)))*T)
        W=0; kp=0
        for b,(x,y) in enumerate(B):
            h=-np.exp(1j*A[b])*(q.S[x][0]+1j*q.S[x][1])@(q.S[y][0]-1j*q.S[y][1]); h=-(h+h.conj().T); W=W+k*h-4*(np.exp(-1j*A[b])*KK[x,y]).real*q.S[x][2]@q.S[y][2]; kp=max(kp,abs(KK[x,y]))
        noise=.5*np.sum(l[act]*t[act]**2/K[act]); V=n; ev=lambda X:np.linalg.eigvalsh(X)
        four=max(four,np.abs(ev(UHU-H-W)).max()/(k*k*d*V))
        mi[0]=min(mi[0],ev(R2-gain+(k*k/25)*V*mx*q.I)[0]/(k*k*V*mx)); three=max(three,-ev(R2-gain)[0]/(k*k*V*mx))
        mi[1]=min(mi[1],ev(d*V*e0*(k+kp)*q.I+2*kp*(H-E0*q.I)-W)[0]/V)
        mi[2]=min(mi[2],ev(UHU-E0*q.I-R2+noise*q.I)[0]/V)
        rhs=gain-noise*q.I-W-6.6*d*k*k*V*q.I-(k*k/25)*V*mx*q.I; mi[3]=min(mi[3],ev(H-E0*q.I-rhs)[0]/V); best=max(best,ev(rhs)[-1]/V)
        # (c) Prop 6: Gibbs and random states
        nt=[(q.op(W3(np.outer(u[:,j],cu[j]))*T00)) for j in range(n)]
        for Te in (.1,.5,2.):
            w=ev(Ham(n,B,np.zeros(len(B)),q.S)); F0=-Te*np.log(np.exp(-(w-w[0])/Te).sum())+w[0]
            ee,vv=np.linalg.eigh(H if tr%2 else H+rng.normal()*W); pr=np.exp(-(ee-ee[0])/Te); pr/=pr.sum(); rho=(vv*pr)@vv.conj().T; ent=-np.sum(pr[pr>1e-300]*np.log(pr[pr>1e-300]))
            FA=np.sum(rho.T*H).real-Te*ent; ex=Te*sum(2*(1-np.log(2))+np.log(1+2*K[j]*np.sum(rho.T*nt[j]).real) for j in range(n) if act[j])
            mi[4]=min(mi[4],(FA-F0-np.sum(rho.T*(R2-(UHU-H))).real+noise+ex)/V); mi[5]=min(mi[5],(FA-F0-np.sum(rho.T*rhs).real+ex)/V)
    print(Ls,'(i) 4th-order/(dVk^2) max %.3f (<=6.53) | (ii) min eig of R-gain+k^2/25 V max(lt), in units k^2 V max(lt): %.4f (>=0); needed constant %.4f (allowed .04) | W bound %.4f | exact pointer ineq %.4f | (3.2) %.4f, largest value of its right side/V %.3f | site spread of a0,b0 over k %.1e | Prop 6 exact %.4f, as stated %.4f'%(four,mi[0],three,mi[1],mi[2],mi[3],best,mb,mi[4],mi[5]),flush=True)
run((4,),18,60000); run((2,2),18,60000); run((6,),9,40000)
if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>6e8: sys.exit('MEM')
r=np.linspace(1e-3,200,2000001); print('scalar bounds: max |cos r+1-2 sin r/r|/(r^2/6) = %.6f, max |sin r-2(1-cos r)/r|/(r^3/12) = %.6f'%((abs(np.cos(r)+1-2*np.sin(r)/r)/(r*r/6))[50:].max(),(abs(np.sin(r)-2*(1-np.cos(r))/r)/(r**3/12))[50:].max()))
# Golden-Thompson step with one literal pointer, ring of 2 (two bonds), Fock space
n,B=torus((2,)); S=[[emb(M,i,n) for M in sig] for i in range(n)]; N=20; a=np.diag(np.sqrt(np.arange(1,N)),1); lo=9
for tr in range(4):
    A=rng.uniform(-3,3,2); l,u=modes(n,B,A); j=1; T=[.3,1.][tr%2]; ep,de=rng.uniform(.3,1,2); om=np.sqrt(ep/(de+l[j])); X=(a+a.T)*np.sqrt(om/2)*1.; P=-1j*(a-a.T)/np.sqrt(2*om); I=np.eye(N)
    x=np.kron(X,I); y=np.kron(I,X); z=x+1j*y; dj=sum(np.conj(u[i,j])*(S[i][0]-1j*S[i][1]) for i in range(n)); X2,P2=X@X,(P@P).real
    HH=np.kron(np.eye(N*N),Ham(n,B,A,S))+np.kron((l[j]+de)*(np.kron(X2,I)+np.kron(I,X2))+ep*(np.kron(P2,I)+np.kron(I,P2)),np.eye(4))-l[j]*(np.kron(z.conj(),dj)+np.kron(z,dj.conj().T))
    w=np.linalg.eigvalsh(HH); Ft=w[0]-T*np.log(np.exp(-(w-w[0])/T).sum()); w=np.linalg.eigvalsh(Ham(n,B,0*A,S)); F0=w[0]-T*np.log(np.exp(-(w-w[0])/T).sum()); lo=min(lo,Ft-F0-2*T*np.log(2*np.sqrt(ep*de)/T))
print('Golden-Thompson with a literal pointer: min F_tot-F(0)-2T ln(2 sqrt(eps del)/T) = %.4f (>=0)'%lo)
print('RESULT tests_pointer done rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//10**6)

# tests_winding.py: tests of Section 10 by exact diagonalisation (floating point): trace inequality with a literal pointer, second moments, the inequality of Falk and Bruch, winding numbers, controls.
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(5); Sm=np.array([[0,0],[1,0]],float); Sp=Sm.T; S3=np.diag([.5,-.5])
def op(o,x,V): return np.kron(np.kron(np.eye(2**x),o),np.eye(2**(V-1-x)))
class Tor:
    def __init__(s,L):
        s.L=L; s.sites=list(itertools.product(*map(range,L))); ix={x:i for i,x in enumerate(s.sites)}; s.V=len(s.sites); s.d=len(L); s.b=[(i,ix[tuple((c+(m==k))%L[k] for k,c in enumerate(x))],m) for x,i in ix.items() for m in range(s.d)]
        s.m=[op(Sm,x,s.V) for x in range(s.V)]; s.z=[op(S3,x,s.V) for x in range(s.V)]; s.N=np.diag(sum(s.z)).round().astype(int)
    def H(s,A,de=0,lam=0): # A per bond
        h=sum(-(np.exp(1j*a)*s.m[x].T@s.m[y]+np.exp(-1j*a)*s.m[y].T@s.m[x])+de*s.z[x]@s.z[y] for (x,y,_),a in zip(s.b,A)); return h+lam*sum((-1)**sum(p)*z for p,z in zip(s.sites,s.z))
    def lap(s,A):
        D=np.zeros((len(s.b),s.V),complex)
        for k,((x,y,_),a) in enumerate(zip(s.b,A)): D[k,x]+=1; D[k,y]-=np.exp(1j*a)
        return D
    def tw(s,ph): return np.array([ph/s.L[0]*(m==0) for *_,m in s.b])
def Z(H,T): e=np.linalg.eigvalsh(H); return np.exp(-(e-e[0])/T).sum(),e[0]
# 1. trace inequality of the proof of Lemma 9.2 with one real pointer: Tr exp(-Htot/T) <= Z(0)/(2 sinh(Om/T)); the oscillator is truncated (that lowers the trace)
def t1(de,lam,th=1.,n=26,trials=60):
    R=Tor((4,)); a=np.diag(np.sqrt(np.arange(1,n)),1); worst=0
    for _ in range(trials):
        A=rng.uniform(-np.pi,np.pi,4)*rng.choice([0,1]); D=R.lap(A); l,u=np.linalg.eigh(D.conj().T@D); j=rng.integers(1,4); T=np.exp(rng.uniform(-2,.7)); eps=np.exp(rng.uniform(-6,0)); dl=np.exp(rng.uniform(-6,0)); q=((th*l[j]+dl)/eps)**.25; x=(a+a.T)/np.sqrt(2)/q; p2=-((a-a.T)@(a-a.T))/2*q*q
        d=sum(np.conj(u[x_,j])*R.m[x_] for x_ in range(4)); H=np.kron(R.H(A,de,lam),np.eye(n))+np.kron(np.eye(16),eps*p2+(dl+th*l[j])*x@x)-l[j]*np.kron(d+d.conj().T,x); z,e=Z(H,T); z0,e0=Z(R.H(0*A,de,lam),T); worst=max(worst,z/z0*np.exp((e0-e)/T)*2*np.sinh(np.sqrt(eps*dl)/T))
    return worst
print('1. max Tr/bound: XY %.4f | del=1 %.4f | lam=.7 %.4f | CONTROL |h|^2 times .4: %.3f | CONTROL isotropic ferromagnet del=-2: %.3f'%(t1(0,0),t1(1,0),t1(0,.7),t1(0,0,.4),t1(-2,0)),flush=True)
# 2. Duhamel bound l_j b_j<=1 and second moment c_j=(2/V)sum<hop-4cos S3S3>, c_j<=2D_j, for twists
def spec(R,ph,T,de=0,lam=0):
    A=R.tw(ph); H=R.H(A,de,lam); e,U=np.linalg.eigh(H); w=np.exp(-(e-e[0])/T); w/=w.sum(); D=R.lap(A); out=[]; hop=[-2*np.real(np.exp(1j*a)*np.trace((U*w)@U.conj().T@(R.m[x].T@R.m[y]))) for (x,y,_),a in zip(R.b,A)]; zz=[np.real(np.trace((U*w)@U.conj().T@(R.z[x]@R.z[y]))) for x,y,_ in R.b]
    for q in itertools.product(*[2*np.pi*np.arange(n)/n for n in R.L]):
        u=np.array([np.exp(1j*np.dot(q,x)) for x in R.sites])/np.sqrt(R.V); l=np.linalg.norm(D@u)**2; d=U.conj().T@sum(np.conj(u[x])*R.m[x] for x in range(R.V))@U; W=e[:,None]-e[None,:]; P=(w[:,None]+w[None,:])/2*abs(d)**2; th=np.tanh(W/(2*T)); b=(P*np.where(abs(W)<1e-9,1/T,2*th/np.where(W==0,1,W))).sum(); c=(P*2*W*th).sum()
        c2=2/R.V*sum(-h-4*np.cos(q[m]+a)*z for h,z,(_,_,m),a in zip(hop,zz,R.b,A)); out.append((l,b,c,c2,P.sum()))
    return np.array(out),e
for L in ((2,2,2),(4,2),(8,)):
    R=Tor(L); r=[]; r2=[]; bad=0
    for ph in (0,1.5,np.pi):
        for T in (.2,.6,1.5):
            o,e=spec(R,ph,T); k=o[:,0]>1e-9; r.append((o[k,0]*o[k,1]).max()); r2.append(abs(o[:,2]-o[:,3]).max()); F=.5*np.sqrt(o[k,1]*o[k,2])/np.tanh(np.sqrt(o[k,2]/o[k,1])/2/T); bad+=(o[k,4]>F+1e-9).sum()
    fer=max((lambda o:(o[o[:,0]>1e-9,0]*o[o[:,0]>1e-9,1]).max())(spec(R,0,T,-2)[0]) for T in (.2,.6,1.5))
    print('2.',L,'max l_j b_j %.4f (phi=0: %.4f) | c_j formula error %.1e | Falk-Bruch violations %d | CONTROL ferromagnet max l b %.3f'%(max(r),max(r[:3]),max(r2),bad,fer),flush=True)
# 3. winding numbers: P(w)>=0, F''(0)=T<W^2>, Z_{V/2} largest, the Fourier inequality; control with a frustrated ring
def wind(R,T,sgn=1,M=48,extra=None):
    ph=2*np.pi*np.arange(M)/M; z=[]
    for p in ph: H=-sgn*-R.H(R.tw(p)); z.append(np.exp(-(np.linalg.eigvalsh(H)+20)/T).sum())
    z=np.array(z)/z[0]; return np.fft.fft(z).real/M,z
for L in ((2,2,2),(4,2),(8,)):
    R=Tor(L)
    for T in (.3,1.):
        P,z=wind(R,T); w=np.fft.fftfreq(48,1/48); W2=(P*w*w).sum(); H0=R.H(R.tw(0)); zn=[np.exp(-np.linalg.eigvalsh(H0[np.ix_(R.N==m,R.N==m)])/T).sum() for m in range(-R.V//2,R.V//2+1)]; F2=-T*(2*z[1]-2*z[0])/(2*np.pi/48)**2; four=max((np.pi**2/3-4*z[i]-4/9*z[3*i%48]-(np.pi**2/2-4-4/9))/(2*np.pi*i/48)**2 for i in range(1,25))
        print('3.',L,'T',T,'min P(w) %.1e | T<W^2> %.4f, difference quotient %.4f, Fourier bound %.4f, bound 2(1-cos) %.4f | Z_N largest at N=V/2: %s'%(P.min(),T*W2,F2,T*four,T*max(2*(1-z[i])/(2*np.pi*i/48)**2 for i in range(1,25)),np.argmax(zn)==R.V//2),flush=True)
P,_=wind(Tor((5,)),.3,-1); print('3. CONTROL ring of 5, wrong sign of the hopping: min P(w) = %.3f (negative: no probability)'%P.min())
# 4. second order cost of the rotation for S3S3: -2k S3S3+(1/2)|K|hop', hop' some phase
k,K=.3,.17*np.exp(.8j); C=2*np.array([[k,K],[np.conj(K),k]]); q=np.linalg.cholesky(C); m=[op(Sm,x,2) for x in (0,1)]; z=[op(S3,x,2) for x in (0,1)]; ZZ=z[0]@z[1]; tot=0
for a in range(2):
    for ph in (1,1j): f=q[:,a]*ph/np.sqrt(2); G=.5*sum(np.conj(f[x])*m[x]+f[x]*m[x].T for x in (0,1)); cc=G@(G@ZZ-ZZ@G)-(G@ZZ-ZZ@G)@G; tot=tot-.5*cc
rest=tot+2*k*ZZ; al=np.linalg.eigvalsh(rest)[-1]; print('4. S3S3: remainder after -2k S3S3 has eigenvalues',np.round(np.linalg.eigvalsh(rest),6),'expected +-|K|/2 =',abs(K)/2)
# 5. second order of the trial state U2 U1 (rho x sigma) U1^* U2^* (review, Lemma R; the last two terms of pred: U2 changes the momentum of the pointer): random 5-level system, one real pointer in a thermal state
def t5(zeta,v0=3.,l=.7,T=.8,n=46,cross=True):
    r=np.random.default_rng(3); B=r.normal(size=(5,5))+1j*r.normal(size=(5,5)); e=np.sort(r.normal(size=5)); d=(B+B.conj().T)/3; w=np.exp(-e/T); w/=w.sum(); W=e[:,None]-e[None,:]; chi=np.exp(-W**2/.8); X=chi*d; Y=1j*np.where(abs(W)<1e-12,0,(1-chi)/np.where(W==0,1,W))*d; t=2*l*zeta/T; sc=np.sqrt(zeta/v0)
    a=np.diag(np.sqrt(np.arange(1,n)),1); x=sc*(a+a.T); p=(a-a.T)/(2j*sc); g=((v0-1)/(v0+1))**np.arange(n); g/=g.sum()
    def ex(G): ev,U=np.linalg.eigh(G); return (U*np.exp(-1j*ev))@U.conj().T
    I5=np.eye(5); In=np.eye(n); best=[]
    for sg in (1,-1):
        U=ex(sg*2*l*np.kron(Y,x))@ex(np.kron(X,p)*t); R=(U*np.kron(w,g))@U.conj().T; tr=lambda O:np.einsum('ij,ji->',R,O).real; H=np.kron(np.diag(e),In); z2=tr(np.kron(I5,x@x)); v=np.sqrt(4*tr(np.kron(I5,p@p))*z2); s=lambda v:(v+1)/2*np.log((v+1)/2)-(v-1)/2*np.log((v-1)/2); best.append(tr(H)-(w*e).sum()-2*l*tr(np.kron(d,x))+l*(z2-zeta)+T*(s(v)-s(v0)))
    P=(w[:,None]+w[None,:])/2*abs(d)**2; th=np.tanh(W/2/T); b=np.where(abs(W)<1e-12,1/T,2*th/np.where(W==0,1,W)); Lg=np.log((v0+1)/(v0-1)); pred=l*l*zeta/T*(P*chi**2).sum()*(-4+Lg*v0)-2*l*l*zeta*(P*b*((1-chi**2) if cross else (1-chi)**2)).sum()+l*l*zeta*v0**2/T**2*(P*chi**2*W*th).sum()+4*T*l*l*zeta*Lg/v0*(P*abs(np.where(abs(W)<1e-12,0,(1-chi)/np.where(W==0,1,W)))**2).sum()+4*l*l*zeta*Lg*v0*(P*chi*(1-chi)*np.where(abs(W)<1e-12,0,th/np.where(W==0,1,W))).sum()
    return min(best)/zeta,pred/zeta
for ze in (1e-2,1e-3,1e-4): print('5. zeta',ze,'trial state/zeta %.6f, predicted %.6f'%t5(ze),'| CONTROL other weight in the prediction %.6f'%t5(ze,cross=False)[1])
# 6. smallest variance allowed by 0<=C(phi)<=exp(-G), x=phi^2, G=x-1-ln x (x>=1), units cL/T=1
from scipy.optimize import linprog
w=np.arange(0,40,.1); ph=np.arange(.1,7,.05); C=np.cos(np.outer(ph,w)); x=ph**2; ub=np.where(x>1,x*np.exp(1-x),1); r=linprog(w*w,A_ub=np.vstack([C,-C]),b_ub=np.concatenate([ub,0*ub]),A_eq=np.ones((1,len(w))),b_eq=[1],method='highs'); print('6. LP: smallest <W^2> T/(cL) compatible with all these bounds: %.3f (floating point, grid)'%r.fun)
print('max memory MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); print('RESULT tests_winding done')

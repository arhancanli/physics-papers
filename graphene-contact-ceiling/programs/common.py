# lattice, random contacts, recursive Green function, limit formulas; memory limit, tests and controls
import numpy as np, resource, sys
PI=np.pi; LIM=4/PI; KAPPA=1.0738287464; H=lambda X:np.conj(np.swapaxes(X,-1,-2)); inv=np.linalg.inv; bad=[0]
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>280: print('FAIL: memory',m); sys.exit(3)
    return m
def test(name,ok,info=''):
    print(('ok    ' if ok else 'FAIL  ')+name,info,flush=True); bad[0]+=not ok; mem()
def control(name,accepted,info=''):
    print('CONTROL %s: %s'%(name+' '+info if info else name,'ACCEPTED' if accepted else 'refused'),flush=True); bad[0]+=bool(accepted)
def finish():
    print('peak MB %.0f'%mem()); print('RESULT ok' if not bad[0] else 'RESULT %d problems'%bad[0]); sys.exit(bool(bad[0]))
def tr2(x): return np.trace(x,axis1=-2,axis2=-1).real
def inv2(m):
    a,b,c,d=m[...,0,0],m[...,0,1],m[...,1,0],m[...,1,1]; q=a*d-b*c; o=np.empty_like(m)
    o[...,0,0]=d/q;o[...,0,1]=-b/q;o[...,1,0]=-c/q;o[...,1,1]=a/q; return o
def chain(k,direc):                       # one row (across) or one column (along): block h(k) and hopping V to the next one
    h=np.zeros((1,len(k),2,2),complex); V=np.zeros((2,2),complex)
    if direc=='across': h[0,:,0,1]=h[0,:,1,0]=2*np.cos(k/2); V[1,0]=1
    else: h[0,:,0,1]=np.exp(1j*k); h[0,:,1,0]=np.exp(-1j*k); V[0,1]=V[1,0]=1
    return h,V
def contact(rng,n,kind,r):                # passive matrices W(k)=A(k)-iB(k)B(k)* on the r end rows; 'tr': W(-k)=W(k)^T
    d=2*r; f=lambda:rng.normal(size=(n,1,d,d))+(0 if kind=='tr' else 1j)*rng.normal(size=(n,1,d,d))
    sa=np.exp(rng.normal(0,1,(n,1,1,1)))*(rng.random((n,1,1,1))>.3); sb=np.exp(rng.normal(0,1,(n,1,1,1)))
    A0,A1,B0,B1=f(),f(),f(),f(); kd=(rng.random((n,1,1,1))>.5)*.5
    def W(k):
        z=np.exp(1j*k)[None,:,None,None]; A=(1-kd)*(A0+H(A0))/2+kd*(A1*z+H(A1*z))/2; B=B0+kd*B1*z; return sa*A-1j*sb*sb*(B@H(B))/d
    return W
def fixed(m): return lambda k:np.tile(np.array(m,complex),(1,len(k),1,1))
def strip2(W,h,V,r,left):                 # K=-(h+W) on the r end rows; returns the inverse Green function on the innermost of them
    if r==1: return -h-W
    K=np.zeros(W.shape,complex); K[...,:2,:2]=h;K[...,2:,2:]=h;K[...,:2,2:]=V;K[...,2:,:2]=V.conj().T; Q=-K-W
    a,b=(slice(0,2),slice(2,4)) if left else (slice(2,4),slice(0,2)); return Q[...,b,b]-Q[...,b,a]@inv2(Q[...,a,a])@Q[...,a,b]
def trans(M,k,WL,WR,r,direc):             # Tr t t* and Tr (t t*)^2 on M rows, recursive Green function from both ends to the middle
    h,V=chain(k,direc); Vd=V.conj().T; mid=M//2; L=strip2(WL,h,V,r,True); R=strip2(WR,h,V,r,False)
    for j in range(r,mid): L=-h-Vd@inv2(L)@V
    for j in range(M-r,mid,-1): R=-h-V@inv2(R)@Vd
    SL=-h-L; SR=V@inv2(R)@Vd; G=inv2(-h-SL-SR); GL=1j*(SL-H(SL)); GR=1j*(SR-H(SR)); t=GL@G@GR@H(G); return tr2(t),tr2(t@t)
STEP=.11; U=np.arange(-20,20,STEP)+.0371
def lattice(M,WL,WR,r,direc):             # sigma (units e^2/h, spin counted) and Fano factor of the strip with M rows
    T1=T2=0
    for K in ((2*PI/3,4*PI/3) if direc=='across' else (0.,)):
        k=K+U/(np.sqrt(3)/2*M if direc=='across' else M/np.sqrt(3)); a,b=trans(M,k,WL(k),WR(k),r,direc); T1=T1+a.sum(1); T2=T2+b.sum(1)
    return T1*STEP/PI,1-T2/T1
def longstrip(M,*a):                      # error 1/M removed with the lengths M and 2M (2M+3 rows would change nothing but the class)
    s1,f1=lattice(M,*a); s2,f2=lattice(2*M,*a); return 2*s2-s1,2*f2-f1
def phases(W,r,left):                     # contact phases x at the two Dirac momenta, across
    o=[]
    for K in (2*PI/3,4*PI/3):
        k=np.array([K]); h,V=chain(k,'across'); g=inv2(strip2(W(k),h,V,r,left))[:,0]; s=g[:,1,1] if left else g[:,0,0]; o.append(np.angle(1j*s))
    return np.array(o)
def law(xL,xR):                           # Theorems 1 and 2: sigma and F from the phases, arrays (2 valleys, n)
    s=xL+xR; s=np.where(abs(s)<1e-6,1e-6,s); phi=np.cos(xL)*np.cos(xR)*s/np.sin(s); q=2*(1-s/np.tan(s))/s**2; return LIM*phi.mean(0),1-(phi**2*q).sum(0)/phi.sum(0)
E2U=np.zeros((len(U),2,2)); E2U[:,0,0]=np.exp(U); E2U[:,1,1]=np.exp(-U)
def two(Z,Y):                             # limit formula with two mixed valleys: N=Z+E Y E, arrays (n,2,2)
    Z=Z[:,None]; Y=Y[:,None]; Q=(Z+H(Z))/2; P=(Y+H(Y))/2; Ni=inv2(Z+E2U@Y@E2U); t=4*Q@Ni@E2U@P@E2U@H(Ni); a,b=tr2(t).sum(1),tr2(t@t).sum(1); return a*STEP/PI,1-b/a
OM=np.exp(2j*PI/3); VV=np.array([[1,1],[OM,1/OM]]); TAU=np.array([[0,1],[1,0]])
def valley(W,r,left):                     # contact matrix Z for the current along the zigzag lines (k=0)
    k=np.array([0.]); h,V=chain(k,'along'); S=(V@inv2(strip2(W(k),h,V,r,left))@V)[:,0]       # (b_0,a_0)=S(a_1,b_1)
    I=np.broadcast_to(np.eye(2),S.shape); a=np.stack([S[:,1],I[:,0]],1); b=np.stack([S[:,0],I[:,1]],1)   # rows: value at 0, value at 1
    al=inv(VV)@a; be=np.diag([1j,-1j])@inv(VV)@b*-1j; Z=be@inv(al); return Z if left else TAU@Z@TAU
def alonglaw(WL,WR,r,M):
    p=OM**(M-2*r+1); O=np.diag([p,1/p]); return two(valley(WL,r,True),H(O)@valley(WR,r,False)@O)

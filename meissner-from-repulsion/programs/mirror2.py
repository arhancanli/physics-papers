# Own test of Proposition 4.1 (mirror inequality with sources whose kernels carry different phases on different sites of a bond).
# Two cells x (even), y (odd, mirrored), one bond. Cell = 2 sites without spin, hopping with a phase theta, V (n-1/2)(n-1/2), site energy +-nu.
# <<exp K>> is computed exactly: words with constant kernels w_ii' are products of letters eta_i = int a_i(t) dt; the time-ordered traces of all
# subsets of the 8 letters are solved together (F_S' = -H F_S + sum over j in S of sign * letter_j F_(S minus j)).
# Inequality: |<<e^K>>_(A,tx,ty)|^2 <= e^(Omega) Z_u(tx) Z_u(ty). FLOATING POINT. Controls: wrong phase, wrong sign in K must violate it.
import sys,math,itertools,resource,numpy as np
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].isdigit() else 7)
def ferm(n):
    a=[]; Z=np.diag([1.,-1.]); s=np.array([[0.,1.],[0.,0.]])
    for i in range(n):
        m=np.eye(1)
        for j in range(n): m=np.kron(m,Z if j<i else s if j==i else np.eye(2))
        a.append(m)
    return a
def cellH(a,th,nu,V,odd,ht):
    d=a[0].shape[0]; H=np.zeros((d,d),complex); n=[x.T@x-np.eye(d)/2 for x in a]; s=-1 if odd else 1
    for j in range(len(a)-1):
        h=np.exp(1j*th[j])*a[j].T@a[j+1]; H+=-s*ht*(h+h.conj().T)+V*n[j]@n[j+1]
    return H+s*nu*sum(n)
def zk(n,lam,A,tx,ty,W,Th,p,mode=0,steps=60):
    nu,V,ht=p; a=ferm(2*n); ax,ay=a[:n],a[n:]; D=a[0].shape[0]
    H=cellH(ax,tx,nu,V,0,ht)+cellH(ay,ty,nu,V,1,ht)
    for i in range(n): h=np.exp(1j*A[i])*ax[i].T@ay[i]; H=H-lam*(h+h.conj().T)
    if W is None: return np.trace(expm(-Th*H)).real
    L=[ax[0],ax[1],ay[0],ay[1],ax[0].T,ax[1].T,ay[0].T,ay[1].T]; ph=np.exp(1j*(A[0]+A[1]))
    if mode==1: ph=ph.conj()                                   # control: wrong phase
    sg=1. if mode!=2 else -1.                                  # control: D_x + D_y
    w=W; c=[lam*np.conj(w),-sg*lam*ph*np.conj(w),-lam*w,sg*lam*np.conj(ph)*w]  # D_x, D_y, D'_x, D'_y with w_12 = - w_21 = w
    S=256; F=np.zeros((S,D,D),complex); F[0]=np.eye(D); E=expm(-Th/steps/2*H)
    # Strang splitting: half step of H, full step of the sources; error O(step^2), removed by Richardson
    par=np.diag([(-1.)**bin(i).count('1') for i in range(D)])
    def src(F,dt):                                             # exp(dt sum chi_j a_j) with Grassmann chi_j: second order is exact enough (chi_j^2 = 0): apply factors one by one, symmetric
        for j in list(range(8))+list(range(7,-1,-1)):
            G=F.copy()
            bit=1<<j; I=np.array([s for s in range(S) if s&bit]); sg=np.array([(-1.)**bin(s&(bit-1)).count('1') for s in I])
            # chi_j a_j acting from the left; the chi are collected to the left in rising order; a_j passes the chi of S minus j
            m=np.array([(-1.)**bin(s^bit).count('1') for s in I])
            G[I]+=dt/2*(sg*m)[:,None,None]*np.matmul(L[j],F[I^bit]); F=G
        return F
    for k in range(steps): F=np.matmul(E,F); F=src(F,Th/steps); F=np.matmul(E,F)
    T=np.trace(F,axis1=1,axis2=2)                              # coefficient of chi_S (rising order) in Tr T exp(sum chi_j eta_j)
    tot=0
    for sub in range(16):
        s=0; co=1.; lst=[]
        for q,(i,j) in enumerate(((0,1),(2,3),(4,5),(6,7))):
            if sub>>q&1: s|=(1<<i)|(1<<j); co*=c[q]; lst+=[i,j]
        k=len(lst); tot+=co*T[s]*(-1)**(k*(k-1)//2)            # chi_1 eta_1 ... chi_k eta_k = (-1)^(k(k-1)/2) chi_1..chi_k eta_1..eta_k
    return tot
from scipy.linalg import expm
def ratio(n,lam,A,tx,ty,w,Th,p,mode=0):
    f=[zk(n,lam,A,tx,ty,w,Th,p,mode,s) for s in (32,64)]; v=abs((4*f[1]-f[0])/3); z0=np.zeros(n)
    Om=Th*Th*2*abs(w)**2
    return v**2/(np.exp(Om)*zk(n,lam,z0,tx,tx,None,Th,p)*zk(n,lam,z0,ty,ty,None,Th,p))
if __name__=='__main__' and sys.argv[1:2]==['scan']:             # where are the controls false?
    rng=np.random.default_rng(5); o=[]
    for k in range(70):
        lam=rng.uniform(.5,6); p=(0.,-rng.uniform(0,5),rng.uniform(0,.5)); Th=rng.uniform(.3,2.5); w=rng.choice([.15,.4,.9])/Th; z=np.zeros(2); t=np.zeros(1)
        f=[abs(zk(2,lam,z,t,t,w,Th,p,2,s)) for s in (24,48)]; v=(4*f[1]-f[0])/3; Z=zk(2,lam,z,t,t,None,Th,p); o.append((v/Z/np.exp(Th*Th*w*w),lam,p[1],p[2],Th,w*Th))
    for x in sorted(o)[::-1][:8]: print(' '.join('%.4f'%y for y in x))
    sys.exit()
if __name__=='__main__':
    # check of the letters: derivative of Tr exp(-Theta H) with commuting test is replaced by the exact value at lam -> words of one cell
    r=[[],[],[]]
    for k in range(int(sys.argv[2]) if len(sys.argv)>2 else 12):
        n=2; lam=rng.uniform(4.5,6); Th=rng.uniform(1.7,2.3); p=(rng.uniform(-.05,.05),rng.uniform(-2,-.3),rng.uniform(0,.3))
        # nearly tight cases (found with the scan above): strong hop between the cells, the phases of the two sites differ a little, their sum is near pi/2
        s=(.0,.03,.08,.2)[k%4]; g=math.pi/4*rng.uniform(.9,1.1)*rng.choice([-1,1]); d=rng.normal()*s; A=np.array([g+d,g-d]); tx=rng.uniform(-3,3,1); ty=tx+s*rng.normal(size=1)
        w=rng.uniform(.3,.9)/Th*np.exp(1j*rng.uniform(0,6))
        for m in (0,1,2): r[m].append(ratio(n,lam,A,tx,ty,w,Th,p,m))
    for m,t in enumerate(('inequality (must be <= 1)','CONTROL wrong phase','CONTROL wrong sign')):
        print(f'{t}: largest ratio {max(r[m]):.5f}, above 1: {sum(x>1+1e-6 for x in r[m])} of {len(r[m])}; all:',' '.join('%.3f'%x for x in r[m]))
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1<<20)))

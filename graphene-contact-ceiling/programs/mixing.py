# Current ACROSS the zigzag lines, contacts whose period is N atoms: N=2 keeps the valleys apart, N=3 can mix them
from common import *
h=STEP; u=U[abs(U)<16]
def run(M,N,WL,WR):                      # contacts (n,N,N) on the end A atoms (left) and end B atoms (right), basis of the N folded momenta
    S1=S2=0; i=np.arange(N); V=np.zeros((2*N,2*N)); V[N+i,i]=1; mid=M//2
    for k0 in {2:(2*PI/3,PI/3),3:(0.,)}[N]:
        k=k0+u/(np.sqrt(3)/2*M); t=2*np.cos((k[:,None]+2*PI*i/N)/2); h0=np.zeros((1,len(k),2*N,2*N),complex); h0[0,:,i,N+i]=t.T; h0[0,:,N+i,i]=t.T
        SL=np.zeros((len(WL),len(k),2*N,2*N),complex); SR=SL.copy(); SL[:,:,:N,:N]=WL[:,None]; SR[:,:,N:,N:]=WR[:,None]
        for j in range(1,mid): SL=V.T@inv(-h0-SL)@V
        for j in range(M,mid,-1): SR=V@inv(-h0-SR)@V.T
        G=inv(-h0-SL-SR); GL=1j*(SL-H(SL)); GR=1j*(SR-H(SR)); x=GL@G@GR@H(G); S1=S1+tr2(x).sum(1); S2=S2+tr2(x@x).sum(1); mem()
    return S1*h/PI,1-S2/S1
def ext(N,WL,WR,odd=0): a,b=run(120+odd,N,WL,WR),run(240+odd,N,WL,WR); return 2*b[0]-a[0],2*b[1]-a[1]
def fold(P,N,off):                       # atoms at n (A row) or n+1/2 (B row) -> folded momenta
    m=np.arange(N); F=np.exp(2j*PI*np.outer(m+off,m)/N)/np.sqrt(N); return F.conj().T@P@F
def limit(WL,WR,n): d=np.array([1,2]); q=np.array([-(-1.)**n,-1.]); Z=(1j*WL)[:,d][:,:,d]; Y=inv((1j*WR)[:,d][:,:,d]); return two(Z,q[:,None]*Y*q)
rng=np.random.default_rng(2)
def rand(n,N,tr,off):
    o=[]
    for _ in range(n):
        g=lambda:rng.normal(size=(N,N))+(0 if tr else 1j)*rng.normal(size=(N,N)); X,Y=g(),g(); o.append(fold(np.exp(rng.normal())*(X+X.conj().T)/2-1j*np.exp(rng.normal(0,1.2))*Y@Y.conj().T/N,N,off))
    return np.array(o)
for N,tr in ((2,1),(2,0),(3,1),(3,0)):
    s=[];F=[];L=[]
    for odd in (0,1):
        for b in range(3): A,B=rand(20,N,tr,0),rand(20,N,tr,.5); a=ext(N,A,B,odd); s+=list(a[0]);F+=list(a[1]); L+=list(limit(A,B,odd)[0]) if N==3 else []
    s,F=np.array(s),np.array(F); name='period %d, %s, 120 random contacts'%(N,'time reversal' if tr else 'magnetic')
    for a,b in zip(s[::2],F[::2]): print('POINT mix%d %.4f %.4f'%(N,a,b))
    top=(1 if N==2 else KAPPA)*LIM
    test(name,(s<top+(3e-3 if N==2 else 0)).all() and (N==3 or (F>1/3-4e-3).all()),'largest sigma %.4f x 4/pi, smallest F %.4f'%(s.max()/LIM,F.min()))
    if N==3: test('  lattice and limit formula',abs(s-np.array(L)).max()<2e-2,'largest difference %.1e'%abs(s-np.array(L)).max())
print('every third end atom free, the others with contact -ip: sigma/(4/pi), F; three relative positions, 241 rows')
best=0
for p in (1,4,8,16,32):
    r=[]
    for sh in range(3):
        a=np.diag([0,p,p]).astype(complex); b=np.roll(np.roll(a,sh,0),sh,1); e=ext(3,fold(-1j*a,3,0)[None],fold(-1j*b,3,.5)[None],1); r.append('%.4f %.4f'%(e[0][0]/LIM,e[1][0])); best=max(best,e[0][0])
    print('  p =',p,r)
s=np.array([0,1,-1])/2**.5; c=np.array([2,-1,-1])/6**.5; o=np.ones(3)/3**.5; P=1e4*np.outer(s,s)+2.6967*np.outer(c,c)+np.outer(o,o)
e=ext(3,fold(-1j*P,3,0)[None],fold(-1j*np.roll(np.roll(P,1,0),1,1),3,.5)[None],1); x=e[0][0]/LIM
test('tuned contact with period three',1.073<x<KAPPA,'sigma %.5f x 4/pi, F %.4f'%(x,e[1][0]))
control('sigma <= 4/pi for contacts that mix the valleys',x<=1); control('F >= 1/3 for contacts that mix the valleys',e[1][0]>=1/3); control('sigma <= 4/pi when every third end atom is free',best<=LIM)
finish()

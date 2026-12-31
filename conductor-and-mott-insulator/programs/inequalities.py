# The single steps of the proofs, tested on small systems (floating point; numpy, scipy). Every block has a control that must be refused.
import numpy as np, itertools, sys, resource
import scipy.sparse as sp, scipy.sparse.linalg as sl
from math import factorial
rng=np.random.default_rng(5); ok=True
def test(name,c,control=False):
    global ok
    if control: print('CONTROL %s: %s'%(name,'refused' if not c else 'ACCEPTED')); ok&=not c
    else: print('%s: %s'%(name,'ok' if c else 'FAIL')); ok&=bool(c)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)>280: print('FAIL memory'); sys.exit(1)
class Rotors:      # sites 0..n-1, bonds (x,y), charges |q|<=c, total charge Q;  h = (u/2) sum q^2 - sum Re(K_b U_x U_y^*)
    def __init__(s,n,B,c,Q=0):
        a=np.array(list(itertools.product(range(-c,c+1),repeat=n-1)),dtype=np.int16); l=Q-a.sum(1,keepdims=True); a=np.hstack([a,l])[abs(l[:,0])<=c]; w=(2*c+1)**np.arange(n)[::-1]; key=(a+c)@w; s.a=a; s.D=(a.astype(float)**2).sum(1)/2; s.U=[]
        for x,y in B:
            g=np.nonzero((a[:,x]<c)&(a[:,y]>-c))[0]; s.U.append(sp.csr_matrix((np.ones(len(g)),(np.searchsorted(key,key[g]+w[x]-w[y]),g)),shape=(len(a),)*2))
    def E(s,K,u,k=1):
        H=sp.diags(u*s.D).astype(complex)
        for z,U in zip(K,s.U): H=H-(z*U+np.conj(z)*U.T)/2
        if H.shape[0]<700: return np.linalg.eigvalsh(H.toarray())[:k]
        return np.sort(sl.eigsh(H.tocsr(),k=k,which='SA',tol=1e-10,return_eigenvectors=False))
ring=lambda n:[(i,(i+1)%n) for i in range(n)]
# A. gap of the rotors for every one-body matrix 0<=P<=1 (Theorem 2, Proposition on the gap in every field)
w=9.; wn=9.; bad15=0; att=0.
for n,B,c in ((4,list(itertools.combinations(range(4),2)),2),(5,ring(5),2),(6,ring(6),2)):
    R=[Rotors(n,B,c,Q) for Q in (0,1,-1)]; deg=2*len(B)/n
    for k in range(25):
        X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); V=np.linalg.qr(X)[0]; p=(rng.random(n)<.5)*1. if k%2 else rng.random(n); P=V@np.diag(p)@V.conj().T
        K=[2*P[y,x] for x,y in B]; S=max(sum(abs(z) for z,b in zip(K,B) if x in b) for x in range(n)); att=max(att,S/np.sqrt(deg)); u=8*np.sqrt(deg)*(1+(k%5)/4)
        e=R[0].E(K,u,2); g=min(R[1].E(K,u)[0],R[2].E(K,u)[0])-e[0]; b=u/4*(1+np.sqrt(1-8*S/u)); w=min(w,g/b); wn=min(wn,(e[1]-e[0])/(2*b)); bad15+=g<1.5*b
print('A. 75 random P: charge gap / bound >= %.3f, neutral gap / bound >= %.3f, largest S / (2 t sqrt(k) /2) = %.3f'%(w,wn,att)); test('gap in every field',w>=1-1e-9 and wn>=1-1e-9 and att<=1+1e-12); test('gap bound times 1.5',bad15==0,True)
# B. insulating current: rings with uniform coupling J, S = 2J, bound (u L/16) q/(1-q)^2, q = (8S/u)^L
r=[]
for L in (3,4,5,6):
    R=Rotors(L,ring(L),2 if L>4 else 3); 
    for f in (1.5,3.):
        J=1.; u=16*J*f; h=1e-3; j=max(abs(R.E([J*np.exp(1j*(A+h))]*L,u)[0]-R.E([J*np.exp(1j*(A-h))]*L,u)[0])/(2*h*L) for A in np.linspace(0,2*np.pi/L,9)[1:-1]); q=(1/f)**L; r.append((j,u*L/16*q/(1-q)**2))
print('B. current per site / bound:',' '.join('%.1e/%.1e'%x for x in r)); test('current below the bound',all(a<=b for a,b in r)); test('current exactly zero at finite size',r[0][0]<1e-9,True)
# C. bond inequality (I2) for integer and half-integer charges
def m1(K,l,s,c=20): q=np.arange(-c,c+1)+s; return np.linalg.eigvalsh(np.diag(l*q*q)-K/2*(np.eye(len(q),k=1)+np.eye(len(q),k=-1)))[0]
G=[(K,l,s) for K in np.linspace(.1,8,40) for l in (.3,1.,4.) for s in (0,.5)]; test('C. bond inequality',min(m1(*x)+x[0]**2/x[1] for x in G)>=-1e-10); test('bond inequality with K^2/(4 lambda)',min(m1(*x)+x[0]**2/(4*x[1]) for x in G)>=0,True)
r=[]
for L in (3,4):
    R=Rotors(L,ring(L),9)
    for sr in (.1,.3,1.,3.): h=1e-3; r.append((1+(R.E([1+h]*L,sr)[0]-R.E([1-h]*L,sr)[0])/(2*h*L))/(3*np.sqrt(sr/6)))
print('C2. (1-g)/bound:',' '.join('%.3f'%x for x in r)); test('order of neighbours',max(r)<=1); test('order of neighbours, constant divided by 5',max(r)<=.2,True)
# D. convexity of the entropy (I3)
S=lambda P:(lambda x:-(x*np.log(x)+(1-x)*np.log(1-x)).sum())(np.clip(np.linalg.eigvalsh(P),1e-15,1-1e-15)); m=9.
for _ in range(400):
    X=rng.normal(size=(5,5))+1j*rng.normal(size=(5,5)); e,V=np.linalg.eigh((X+X.conj().T)*rng.uniform(.01,1.5)); h=(V*e)@V.conj().T; P0=(V/(1+np.exp(e)))@V.conj().T; W=np.linalg.qr(rng.normal(size=(5,5))+1j*rng.normal(size=(5,5)))[0]; P=(W*(rng.random(5)*.5+.25))@W.conj().T; t=rng.uniform(.05,1); P=(1-t)*P0+t*P; m=min(m,(np.trace(h@(P-P0)).real-S(P)+S(P0))/np.linalg.norm(P-P0)**2)
print('D. smallest quotient %.4f'%m); test('entropy inequality, constant 2',m>=2); test('entropy inequality, constant 2.2',m>=2.2,True)
# E. chessboard step of (I4): ring of 4 rotors, and harmonic lattices 4x4, 6x6 with the corner formula
R=Rotors(4,ring(4),5); v=9.; rev=0; di=0
for _ in range(60):
    u=10**rng.uniform(-.7,.7); J=rng.uniform(0,2,4); e=R.E(J,u)[0]; un=np.mean([R.E([j]*4,u)[0] for j in J]); v=min(v,e-un); rev+=e>un+1e-7; di+=R.E(J*np.exp(2j*np.pi*rng.random(4)),u)[0]<e-1e-8
hv=9.; one=0
for L in (4,6):
    ix=lambda a,b:(a%L)*L+b%L; k=2*np.pi*np.arange(L)/L; un=lambda a,b:.5*np.sqrt(np.maximum(0,a*(2-2*np.cos(k))[:,None]+b*(2-2*np.cos(k))[None,:])).sum()-L*L*(a+b)
    for _ in range(60):
        J=rng.uniform(.05,2,(2,L,L)) if _%2 else np.exp(rng.normal(0,1.5,(2,L,L))); A=np.zeros((L*L,)*2)
        for a in range(L):
            for b in range(L):
                for y,z in ((ix(a+1,b),J[0,a,b]),(ix(a,b+1),J[1,a,b])): x=ix(a,b); A[x,x]+=z;A[y,y]+=z;A[x,y]-=z;A[y,x]-=z
        e=.5*np.sqrt(np.maximum(0,np.linalg.eigvalsh(A))).sum()-J.sum(); ch=0.
        for a in range(L):
            for b in range(L):
                for p in (0,1):
                    for q in (0,1): ch+=un(J[0,a,(b+q)%L],J[1,(a+p)%L,b])/(4*L*L)
        hv=min(hv,e-ch); one+=e<un(J[0].mean(),J[1].mean())-1e-9
print('E. smallest margins: rotors %.4f, harmonic %.4f'%(v,hv)); test('chessboard inequality',v>-1e-8 and hv>-1e-9 and di==0); test('reversed chessboard inequality',rev==0,True); test('energy above the energy of the mean coupling',one==0,True)
# F. phases: a ladder of two rings of 4 sites; E(phases) >= mean over the two rings of the energy with that ring copied and trivial rungs
B=[(i,(i+1)%4) for i in range(4)]+[(4+i,4+(i+1)%4) for i in range(4)]+[(i,i+4) for i in range(4)]; R=Rotors(8,B,1); v=9.; rev=0
for _ in range(25):
    a=rng.uniform(-1,1,(2,4))*rng.uniform(.2,3); c=rng.uniform(-3,3,4); u=rng.uniform(.3,3); f=lambda x,y,z: R.E(np.exp(1j*np.r_[x,y,z]),u)[0]; e=f(a[0],a[1],c); m=(f(a[0],a[0],0*c)+f(a[1],a[1],0*c))/2; v=min(v,e-m); rev+=e>m+1e-7
print('F. smallest margin %.5f'%v); test('phase chessboard',v>-1e-8); test('reversed phase chessboard',rev==0,True)
# G. closed walks on the cubic lattice: comb surface with medians; Delta_4 = 8D, 0 <= Delta_6 <= (D/3) sum of B^2 on the 8^3 torus
wb=0.; sm=0
for _ in range(3000):
    n=2*rng.integers(1,4,3); s=np.repeat([0,1,2],n); sg=np.concatenate([np.repeat([1,-1],k//2) for k in n]); o=rng.permutation(len(s)); s=s[o]; sg=sg[o]; E=np.eye(3,dtype=int); x=np.cumsum(np.vstack([np.zeros(3,int),sg[:,None]*E[s]]),0)[:-1]; c3=int(np.sort(x[s<2,2])[(s<2).sum()//2]); c2=int(np.sort(x[s==0,1])[(s==0).sum()//2]); a=abs(x[s<2,2]-c3).sum()+abs(x[s==0,1]-c2).sum(); b=(n[0]*n[1]+n[0]*n[2]+n[1]*n[2])/4; wb=max(wb,a/b); sm+=a>.5*b
L=8; N=L**3; ix=lambda v:(v[0]%L)*L*L+(v[1]%L)*L+v[2]%L; W6=sum(factorial(6)//(factorial(a)*factorial(b)*factorial(3-a-b))**2*((2*a*2*b+2*a*2*(3-a-b)+2*b*2*(3-a-b))/4)**2 for a in range(4) for b in range(4-a)); q=[]
for amp in (.2,3.):
    al=rng.uniform(-amp,amp,(3,L,L,L)); X=np.zeros((N,N),complex); X0=np.zeros((N,N)); D=0.
    for v in itertools.product(range(L),repeat=3):
        for m in range(3):
            y=list(v); y[m]+=1; X[ix(v),ix(y)]=np.exp(1j*al[(m,)+v]); X0[ix(v),ix(y)]=1
    for m,k in ((0,1),(0,2),(1,2)): D+=(1-np.cos(al[m]+np.roll(al[k],-1,m)-np.roll(al[m],-1,k)-al[k])).sum()
    X=X+X.conj().T; X0=X0+X0.T; Y=X@X; Y0=X0@X0; d4=(abs(Y0)**2).sum()-(abs(Y)**2).sum(); Y=Y@X; Y0=Y0@X0; d6=(abs(Y0)**2).sum()-(abs(Y)**2).sum(); q.append((d4/D,d6/(D/3*W6)))
print('G. surface/bound <= %.3f; Delta_4/D, Delta_6/bound:'%wb,' '.join('%.6f %.4f'%(float(a),float(b)) for a,b in q)); test('closed walks',wb<=1 and all(abs(a-8)<1e-8 and 0<=b<=1 for a,b in q)); test('surface bound halved',sm==0,True)
# H. static twist: rings with random hopping |t_b|<=1 and random potential; dependence on the total phase falls like exp(-kappa L)
T=.3; ka=np.arcsinh(np.pi*T/2); z=[]
for L in (6,12,18):
    d=[]
    for k in range(20):
        t=(rng.uniform(.5,1,L) if k else np.ones(L)); v=(rng.normal(0,1,L) if k else np.zeros(L)); H=np.diag(v).astype(complex)
        def F(p):
            M=H.copy(); 
            for i in range(L): w=-t[i]*np.exp(1j*p/L); M[i,(i+1)%L]+=w; M[(i+1)%L,i]+=np.conj(w)
            return T*np.logaddexp(0,-np.linalg.eigvalsh(M)/T).sum()
        d.append(max(abs(F(p)-F(0)) for p in (1.5,3.)))
    z.append(max(d)/L*np.exp(ka*L)); print('H. L=%d largest change %.2e, times exp(kappa L)/L: %.3f'%(L,max(d),z[-1]))
test('static twist exponentially small',max(z)<3); test('rate 2 kappa',z[-1]*np.exp(ka*18)<3,True)
print('peak %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10))); print('RESULT ok' if ok else 'RESULT FAILED')

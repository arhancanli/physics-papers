# Test 3 (written separately from torus_1 and torus_2, from the statements of the paper only).
# (A) constants in floating point: W by exact return probabilities of the walk on Z^4, tail bound; I; polygon bound; 8 G M^2.
# (B) 4 x 2 torus: G M_x M_y decoupled by signs, 1+g M_x M_y = E_s (1+s sqrt(g) M_x)(1+s sqrt(g) M_y): Z = E_s det(D + diag); only minors.
import numpy as np, itertools, math, resource
bad=0; nchk=0
def chk(c,name):
    global bad,nchk; nchk+=1
    if not c: bad+=1; print('BAD',name)
# ---------- (A)
N=6000; lf=np.zeros(2*N+3); lf[1:]=np.cumsum(np.log(np.arange(1,2*N+3)))
def lb(n,k): return lf[n]-lf[k]-lf[n-k]
W=0.0; I2=I4=None
for n in range(N+1):                      # closed walks of 2n steps on Z^4 = C(2n,n) sum_k C(n,k)^2 C(2k,k) C(2n-2k,n-k)
    k=np.arange(n+1); e=2*lb(n,k)+lb(2*k,k)+lb(2*(n-k),n-k)+lb(2*n,n)-2*n*math.log(8)
    p=float(np.exp(e).sum()); W+=p
    if n==1: I2=p
    if n==2: I4=p
    if n in (10,100,1000,6000): print('n',n,'p*n^2',p*n*n,'(limit 2/pi^2 =',2/math.pi**2,')')
# tail: cos p <= 1-2p^2/pi^2, so p_2n <= 2 (sqrt(pi)/2)^4 / n^2 = pi^2/(8 n^2); sum_{n>N} <= pi^2/(8N)
Wup=W*(1+1e-9)+math.pi**2/(8*N)
print('W partial',W,'upper',Wup, 'I2',I2,'I4',I4)
chk(Wup<1.24,'W<1.24'); chk(abs(I2-1/8)<1e-12,'I2'); chk(abs(I4-10.5/256)<1e-12,'I4')
Iup=0.24+0.5*(math.sqrt(1/8)-1/8+math.sqrt(1/8*10.5/256)); print('I <=',Iup); chk(Iup<=0.3901,'I')
kap=7**7/8**6; print('kappa',kap,'kappa*3.9',kap*3.9,'smallest G',12.25/kap,'rate -ln q at 3.9',0.5*math.log(4*kap*3.9/49)); chk(kap*3.9>12.25,'q<1')
phi=6/7*1.24-1; print('phi bound',phi)
lhs=(1-0.0629)*31.2/33.2-2*0.3901; print('8 G M^2 >=',lhs,'M >=',math.sqrt(lhs/31.2)); chk(lhs>=0.10 and math.sqrt(lhs/31.2)>=0.056,'0.10')
# Hartree and Hartree-Fock critical couplings (information)
a=4*W/8; print('A^-1(0,0)',a,'Hartree Gc',1/(8*a),'Hartree-Fock Gc',8*a/(8*a-0.5)**2)
# ---------- (B)
L1,L2=4,2; V=8; idx={(a,b):a+L1*b for a in range(L1) for b in range(L2)}; xy={v:k for k,v in idx.items()}
eps=np.array([(-1)**(sum(xy[v])) for v in range(V)])
D=np.zeros((V,V)); adj={}
for (a,b),v in idx.items():
    for mu,(L,eta) in enumerate(((L1,1),(L2,(-1)**a))):
        c=[a,b]; c[mu]+=1; s=1
        if c[mu]==L: c[mu]=0; s=-1
        w=idx[tuple(c)]; D[v,w]+=0.5*eta*s; D[w,v]-=0.5*eta*s
        adj[(min(v,w),max(v,w))]=adj.get((min(v,w),max(v,w)),0)+1
pairs=list(adj.items()); nb=len(pairs); chk(sum(adj.values())==16,'bonds')
sg=np.array(list(itertools.product((1,-1),repeat=nb)),dtype=float)
subs=[tuple(i for i in range(V) if (A>>i)&1) for A in range(1<<V)]
def run(G,m):
    f=np.zeros((len(sg),V))
    for j,((v,w),mult) in enumerate(pairs):
        r=np.sqrt(complex(G*mult)) if G<0 else math.sqrt(G*mult)
        if G<0: f=f.astype(complex)
        f[:,v]+=sg[:,j]*r; f[:,w]+=sg[:,j]*r
    K=np.repeat(D[None].astype(f.dtype),len(sg),0); d=np.arange(V)
    prodcorr=np.ones(len(sg))
    # (1+s r M_x) for each bond: product over bonds at x of (1+s r M_x) = 1 + (sum s r) M_x exactly since M_x^2=0
    K[:,d,d]+=f+m
    ZA=np.zeros(1<<V)
    for A,sub in enumerate(subs):
        rest=[i for i in range(V) if i not in sub]
        ZA[A]=(np.linalg.det(K[:,rest][:,:,rest]).mean().real if rest else 1.0)
    S=np.zeros((V,V))
    for x in range(V):
        for y in range(V):
            rr=[i for i in range(V) if i!=y]; cc=[i for i in range(V) if i!=x]
            S[x,y]=((-1)**(x+y)*np.linalg.det(K[:,rr][:,:,cc])).mean().real
    return ZA[0],ZA/ZA[0],S/ZA[0]
nbrs=[[w for w in range(V) if D[v,w]!=0] for v in range(V)]
def walks(MA,x,y):
    tot=0.0; st=[(x,(x,),1.0)]
    while st:
        v,path,wt=st.pop()
        if v==y: tot+=wt*MA[sum(1<<i for i in path)]; continue
        for w in nbrs[v]:
            if w not in path: st.append((w,path+(w,),-wt*D[v,w]))
    return tot
# note: with L2=2 the antiperiodic double bond gives D[v,w] = 1 (two hops of the same sign)
for G,m in ((3.9,0.0),(3.9,0.25),(0.3,0.0),(0.3,0.4),(12.0,0.05)):
    Z,MA,S=run(G,m); z=Z**(1/V)
    chk(Z>0 and MA.min()>=-1e-12,'pos'); 
    chk(max(MA[A]*z**bin(A).count('1') for A in range(1<<V))<=1+1e-9,'chessboard')
    err=max(abs(S[x,y]-walks(MA,x,y)) for x in range(V) for y in range(V)); chk(err<1e-9,'walk formula'); 
    c=np.array([[0 if x==y else MA[(1<<x)|(1<<y)] for y in range(V)] for x in range(V)]); M=MA[1]
    one=m*M+G*sum(mult*c[p] for p,mult in pairs if 0 in p)+D[0]@S[:,0]; chk(abs(one-1)<1e-9,'sum rule')
    worst=9
    for n1 in range(L1):
        for n2 in range(L2):
            p=(2*math.pi*n1/L1,2*math.pi*n2/L2); E=2-math.cos(p[0])-math.cos(p[1]); ph=np.array([p[0]*xy[v][0]+p[1]*xy[v][1] for v in range(V)])
            ch=(np.cos(ph)*c[0]).sum(); cs=-(np.cos(ph)*eps*c[0]).sum()
            if E>1e-9: worst=min(worst,1/(2*G*E)-ch,1/(2*G*E)-cs); chk(1/(2*G*E)-ch>=-1e-10,'IR long'); chk(1/(2*G*E)-cs>=-1e-10,'IR trans')
    if m>0: chk(abs(-(eps*c[0]).sum()-M/m)<1e-8,'Ward')
    chk(M**2<=c[0,1]+1e-12,'M^2<=c(e)')
    co=np.zeros(V+1)                          # Z(m) coefficients at m=0 from the m=0 run: Lee-Yang
    if m==0:
        for A in range(1<<V): co[bin(A).count('1')]+=MA[A]*Z
        r=np.roots(co[::-1]); chk(np.abs(r.real).max()<1e-6*max(1,abs(r).max()),'Lee-Yang')
    print('G',G,'m',m,'Z',round(Z,6),'M',round(M,6),'c(e)',round(c[0,1],6),'walk err %.1e'%err,'IR margin %.3e'%worst)
# terms of order G and G^2 of S at G=0 against the diagrams of second_order.py: Sigma1 = -v S0, Sigma2 = -v S1 + bubble - crossed
vv=np.zeros((V,V)); 
for (a,b),mult in pairs: vv[a,b]=vv[b,a]=mult
h=0.004; F={k:run(k*h,0.0)[2] for k in (-2,-1,1,2)}; S0=np.linalg.inv(D)
d1=(8*(F[1]-F[-1])-(F[2]-F[-2]))/(12*h); d2=(16*(F[1]+F[-1])-(F[2]+F[-2])-30*S0)/(12*h*h)
Sig1=-vv*S0; S1=-S0@Sig1@S0
bub=S0*(vv@(S0*S0.T)@vv); crs=np.einsum('xu,wy,xw,wu,uy->xy',vv,vv,S0,S0,S0)
Sig2=-vv*S1+bub-crs; S2=S0@Sig1@S0@Sig1@S0-S0@Sig2@S0
print('order G: err %.1e'%abs(d1-S1).max(),' order G^2: err %.1e of size %.2e'%(abs(d2/2-S2).max(),abs(S2).max())); chk(abs(d1-S1).max()<1e-6,'d1'); chk(abs(d2/2-S2).max()<1e-4,'d2')
print('RESULT torus 3','PASS' if bad==0 else 'FAIL','checks',nchk,'bad',bad,'MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)

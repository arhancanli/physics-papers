# Tests, group b, program 2 (floating point; below 200 MB, some seconds).
# (1) Section 6 on two islands and two bars of one rotor each, exact on a grid with walls: E(Theta) from both sides, the shift inequality of Section 6.3, equal currents.
# (2) Lemma 5.2 for 4 against 3 rotors. (3) Lemma 5.3 (b): the dyadic sum for L up to 65536, and a harmonic chain. (4) Proposition 2.5 (b). (5) Constants.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, itertools, math, resource, sys
bad=0
# --- (1)
def ringB(Th,U,J,Ue,c=4,M=161):
    n1=np.arange(-c,c+1.); q=len(n1); I=np.eye(q); Rr=np.diag(np.ones(q-1),-1).astype(complex)  # R=e^{i theta}
    # theta_i measured from alpha_1; bar 1: alpha_1=0 -> theta_1 -> alpha_2=b; bar 2: alpha_2=b -> theta_2 -> Theta (island 1 again)
    lo,hi=max(-np.pi,Th-np.pi),min(np.pi,Th+np.pi); b=np.linspace(lo,hi,M+2)[1:-1]; dx=b[1]-b[0]
    N=np.add.outer(n1,n1).ravel(); n2=(np.add.outer(n1**2,n1**2)).ravel()
    T1=sp.csr_matrix(np.kron(Rr,I)); T2=sp.csr_matrix(np.kron(I,Rr)); Id=sp.identity(M); up=sp.diags([np.ones(M-1)],[1])
    lap=lambda ph: sp.kron(Id,sp.identity(q*q))*2/dx**2-(sp.kron(up,sp.diags(np.exp(1j*ph*dx)))+sp.kron(up,sp.diags(np.exp(1j*ph*dx))).getH())/dx**2
    H=Ue/2*(lap(0*N)+lap(N))+sp.kron(Id,sp.diags(U/2*n2))   # nu_2=-i d/db, nu_1=-(nu_2+N)
    Eb=sp.diags(np.exp(1j*b)); 
    def cs(op): return (op+op.getH())/2
    def sn(op): return (op-op.getH())/2j
    k=lambda A,B: sp.kron(A,B)
    b1=[k(Id,T1), k(Eb,T1.getH())]; b2=[k(Eb.conj(),T2), k(Id*np.exp(1j*Th),T2.getH())]
    H=H-J*sum(cs(x) for x in b1+b2); I1=[J/2*sum(sn(x) for x in B) for B in (b1,b2)]
    w,v=sla.eigsh(H.tocsc(),k=1,sigma=-4*J-1,which='LM'); f=v[:,0]; P=(abs(f.reshape(M,-1))**2).sum(1)
    return w[0],[np.vdot(f,x@f).real for x in I1],P,b
def bar1(p,U,J,c=12):
    n=np.arange(-c,c+1.); q=len(n); R=np.diag(np.ones(q-1),-1).astype(complex); T=R+np.exp(1j*p)*R.T; H=np.diag(U/2*n*n)-J/2*(T+T.conj().T)
    w,v=np.linalg.eigh(H); return w[0],v[:,0],n
for U,J,Ue in ((1.,3.,.02),(4.,2.,.05),(2.,4.,.005)):
    e0,v,n=bar1(0,U,J); a=min((bar1(p,U,J)[0]-e0)/(.5*p*p) for p in np.linspace(.1,np.pi,40)); JS=J*.5; m=2; Lb=2; S=.5
    z=m*(1.14*np.sqrt(Ue*JS)+.289*Ue*np.sqrt(J/U)*Lb**.5); res=[]
    Ths=[0.,.4,.8,1.2]; out=[ringB(t,U,J,Ue) for t in Ths]
    for t,(E,I,P,b) in zip(Ths,out):
        lowb=m*e0+a*S*t*t/m; upb=m*e0+JS*t*t/(2*m)+z; res.append((round(E-m*e0,4),round(lowb-m*e0,4),round(upb-m*e0,4),round(I[0],4),round(I[1],4))); bad+=not(lowb-1e-6<=E<=upb)
    for i in range(3):   # (*): E(Theta+m sigma) <= E(Theta)+(J/2)S m sigma^2+L sin(sigma/L) m Ibar, up to the tails at the walls
        sg=.2; r=out[i][0]+JS/2*m*sg**2+Lb*math.sin(sg/Lb)*sum(out[i][1]); tail=out[i][2][abs(out[i][3])>2.5].sum(); bad+=out[i+1][0]>r+1e-6+20*tail
        res.append(("star",round(r-out[i+1][0],5),"tail %.0e"%tail))
    print("B-test U,J,Ue",U,J,Ue,"(E,low,up,I1,I2):",res)
# --- (2) torus of 4 rotors against a bar of 3 rotors, charge basis
def low(sites,U,J,p,frozen,c=2):
    st=[s for s in itertools.product(range(-c,c+1),repeat=sites) if frozen or sum(s)==0]; ix={s:i for i,s in enumerate(st)}; r=[];cc=[];vv=[]
    for i,s in enumerate(st):
        r.append(i);cc.append(i);vv.append(U/2*sum(x*x for x in s)+0j)
        mv=[((x,-1),(x+1,1),0) for x in range(sites-1)]+([((0,1),0),((sites-1,-1),p)] if frozen else [((sites-1,-1),(0,1),p)])
        for q in mv:
            for sgn in (1,-1):
                t=list(s)
                for x,d in q[:-1]: t[x]+=sgn*d
                j=ix.get(tuple(t))
                if j is not None: r.append(j);cc.append(i);vv.append(-J/2*np.exp(1j*sgn*q[-1]))
    return sla.eigsh(sp.csr_matrix((vv,(r,cc)),shape=(len(st),)*2),k=1,which='SA',return_eigenvectors=False)[0]
for U,J in ((1.,1.),(6.,1.)):
    t0,b0=low(4,U,J,0,False),low(3,U,J,0,True); d=[(round(low(3,U,J,p,True)-b0,4),round(low(4,U,J,p,False)-t0,4)) for p in (.8,2.,np.pi)]; bad+=any(x<y-1e-9 for x,y in d); print("Lemma 1 bar>=torus",U,J,d)
# --- (3)
print("Lemma 2: L, (a) .289 L^.5, dyadic constant (per L^{d-1}, unit (J/U)^.5), harmonic chain")
for L in (4,6,8,14,30,32,62,128,254,1022,1024,2046,8192,16382,65536):
    j=np.arange(1,L); f=1-j/L; K=int(math.log2(L)); g=[f*np.minimum(1,j/2**i) for i in range(K)]; fi=[g[i]-g[i+1] for i in range(K-1)]+[g[-1]]
    assert np.allclose(sum(fi),f); q=0
    for x in fi: y=np.concatenate(([0],x,[0])); q+=(np.sum(np.diff(y)**2)*np.sum(x*x)/4)**.25
    ft=np.array([np.sum(f*np.sin(np.pi*k*j/L)) for k in range(1,min(L,400))])*np.sqrt(2/L); k=np.arange(1,min(L,400)); har=.5*np.sum(ft**2*2*np.sin(np.pi*k/2/L))
    if L>400: har+=.5*np.sum(2/L*(1/np.tan(np.pi*np.arange(400,L)/2/L)/2)**2*2*np.sin(np.pi*np.arange(400,L)/2/L))
    print(L,round(.289*L**.5,3),round(q*q,3),"<= (.34+.48 log2 L)^2 =",round((.34+.48*math.log2(L))**2,3),"harmonic",round(har,3)); bad+=(q*q>(.34+.48*math.log2(L))**2)+(har>q*q)
# --- (4) J=0: exp(-i(pi/Ue)(Ue/2)nu^2) = (1-i)/2 + (1+i)/2 shift by pi on every island
nu=np.arange(-9,10); bad+=not np.allclose(np.exp(-1j*np.pi*nu**2/2),(1-1j)/2+(1+1j)/2*np.exp(1j*np.pi*nu))
for m,k in ((6,1),(16,1),(16,2)):
    bt=2*np.pi*k/m; cnt={}
    for e in itertools.product((0,1),repeat=m):
        w=round(sum((bt+np.pi*(e[(i+1)%m]-e[i])+np.pi)%(2*np.pi)-np.pi for i in range(m))/2/np.pi); cnt[w]=cnt.get(w,0)+1
    print("J=0, time pi/Ue, m,k",m,k,"probability to keep winding k: %.2e = 2^{1-m}"%(cnt[k]/2**m)); bad+=cnt[k]!=2
# --- (5) constants
c=[(2*math.sqrt(math.pi**2/8*(1/3-2/math.pi**2)/2),.568),(6*2**.5*math.pi**2/8*math.e*2**.5,41),(2*math.sqrt(math.pi**2*(1/3-2/math.pi**2)/4),1.14)]; bad+=sum(x>y for x,y in c)
print("sigma: 2 pi/16 = %.4f <= .393, pi - .393 = %.4f > 2.74"%(math.pi/8,math.pi-.393)); bad+=(math.pi/8>.393)+(math.pi-.393<2.74)
print("max rss MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT","FAIL %d"%bad if bad else "all tests passed"); sys.exit(1 if bad else 0)

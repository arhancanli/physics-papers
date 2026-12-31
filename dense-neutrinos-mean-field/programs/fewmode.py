# Few modes in a small box: exact dynamics with every momentum-changing term. Floating point; not part of the proofs.
# Units: mu_nu = sqrt2 G_F n = 1; momenta are P*(a1 z1, a2 z2, a3 z3) with integers z, P = 2 pi/L_1, s = P/mu_nu. eps = G_F P^2 = (2 pi)^3/(sqrt2 N s a1 a2 a3), a1 = 1.
#  way A: pair annihilators N -> N-2 as sparse matrices, Krylov exponential;   way B: bit masks, two-body matrix elements one by one, complete diagonalisation;
#  way C: the complete field with antineutrinos (24 modes) for the start of Theorem 4, Chebyshev expansion;   closed formula: Theorem 4(a) and the three-level formula for unequal sides.
import numpy as np, itertools, sys, json, resource
from array import array
import scipy.sparse as sp
from scipy.sparse.linalg import expm_multiply
from scipy.linalg import expm
def mem(limit=280):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>limit: print('FAIL memory %.0f MB'%m); sys.exit(1)
    return m
ball=lambda r2:[z for z in itertools.product(range(-2,3),repeat=3) if z[0]**2+z[1]**2+z[2]**2<=r2]
def spinor(k,h=-1):                                                     # eigenvector of sigma.k/|k| for the eigenvalue h
    n=np.linalg.norm(k)
    if n==0: return np.array([0,1],complex)
    w,v=np.linalg.eigh(np.array([[k[2],k[0]-1j*k[1]],[k[0]+1j*k[1],-k[2]]])/n); return v[:,0 if h<0 else 1]
def way_A(P,box,start):
    ix={z:i for i,z in enumerate(P)}; k=[np.array(z)*box for z in P]; u=[]
    for q in k:
        n=np.linalg.norm(q); th=np.arccos(q[2]/n) if n>0 else 0.; ph=np.arctan2(q[1],q[0]); u.append((-np.exp(-1j*ph)*np.sin(th/2),np.cos(th/2)))
    s0=tuple(sorted(2*ix[z]+f for z,f in start)); N=len(s0); K0=tuple(sum(P[m//2][c] for m in s0) for c in range(3)); fl=sum(m%2 for m in s0); B=[]
    def rec(st,mom,nf,lo):
        if len(st)==N:
            if mom==K0 and nf==fl: B.append(tuple(st))
            return
        for m in range(lo,2*len(P)):
            z=P[m//2]; rec(st+[m],(mom[0]+z[0],mom[1]+z[1],mom[2]+z[2]),nf+m%2,m+1)
    rec([],(0,0,0),0,0); low={}; r=[];c=[];v=[]
    for j,st in enumerate(B):
        for x in range(N):
            for y in range(N):
                if x==y: continue
                m,q=st[x],st[y]; rest=st[:x]+st[x+1:]; sg=(-1)**(x+rest.index(q)); a,b=u[m//2],u[q//2]
                r.append(low.setdefault((tuple(t for t in rest if t!=q),m%2,q%2),len(low))); c.append(j); v.append(sg*(a[0]*b[1]-a[1]*b[0])/2**.5)
    A=sp.csr_matrix((v,(r,c)),shape=(len(low),len(B)))                   # duplicates are summed: the sum over pairs with the same total momentum
    H=(A.conj().T@A)*(2/N); kin=np.array([sum(np.linalg.norm(k[m//2]) for m in st) for st in B]); occ=np.array([[(2*i in st)+(2*i+1 in st) for i in range(len(P))] for st in B],float)
    return H.tocsr(),kin,occ,B.index(s0),N
def way_B(P,box,start,damage=False):
    n=len(P); k=[np.array(z)*box for z in P]; U=[spinor(q) for q in k]; N=len(start); g=2/N; by={}
    amp=np.array([[(U[i][0]*U[j][1]-U[i][1]*U[j][0])/2**.5 for j in range(n)] for i in range(n)])
    if damage: amp=np.where(abs(amp)>1e-12,.5*amp/np.maximum(abs(amp),1e-12),0)        # the angular factor 1-cos is destroyed
    for i in range(n):
        for j in range(n): by.setdefault(tuple(np.add(P[i],P[j])),[]).append((i,j))
    s0=sum(1<<(P.index(z)+n*f) for z,f in start); below=lambda st,m:bin(st&((1<<m)-1)).count('1'); idx={s0:0}; todo=[s0]; ent=[]
    while todo:
        st=todo.pop(); o=[m for m in range(2*n) if st>>m&1]; row={}
        for x in range(N):
            for y in range(x+1,N):
                m,q=o[x],o[y]; i,f,j,h=m%n,m//n,q%n,q//n; s1=(-1)**(below(st,m)+below(st^(1<<m),q)); t=st^(1<<m)^(1<<q)
                for a,b in by[tuple(np.add(P[i],P[j]))]:
                    M,Q=a+n*f,b+n*h
                    if M==Q or t>>M&1 or t>>Q&1: continue
                    w=t|1<<M|1<<Q; row[w]=row.get(w,0)+2*g*s1*(-1)**(below(t,Q)+below(t|1<<Q,M))*np.conj(amp[a,b])*amp[i,j]
        for w,v in row.items():
            if w not in idx: idx[w]=len(idx); todo.append(w)
            ent.append((idx[w],idx[st],v))
    H=np.zeros((len(idx),)*2,complex)
    for a,b,v in ent: H[a,b]+=v
    S=sorted(idx,key=idx.get); occ=np.array([[(st>>i&1)+(st>>(i+n)&1) for i in range(n)] for st in S],float); return H,occ@np.array([np.linalg.norm(q) for q in k]),occ,0,N
frac=lambda prob,occ,i0,N:abs(prob@occ-occ[i0]).sum(-1)/2/N              # (1/2N) sum_p |n_p(t)-n_p(0)|
res=lambda H,kin:np.where(abs(kin[:,None]-kin[None,:])<1e-9,H,0)         # part of the interaction that conserves the kinetic energy exactly
def dyn_A(M,s,t):
    H,kin,occ,i0,N=M; e=np.zeros(len(kin),complex); e[i0]=1
    if s=='inf': C=H.tocoo(); q=abs(kin[C.row]-kin[C.col])<1e-9; G=sp.csr_matrix((C.data[q],(C.row[q],C.col[q])),shape=H.shape)
    else: G=H+sp.diags(s*(kin-kin[i0]))
    return frac(abs(expm_multiply(-1j*G.tocsc()*t,e))**2,occ,i0,N)
def dyn_B(M,s,ts):
    H,kin,occ,i0,N=M; w,v=np.linalg.eigh(res(H,kin) if s=='inf' else H+np.diag(s*(kin-kin[i0]))); return frac(np.array([abs(v@(np.exp(-1j*w*t)*v[i0].conj()))**2 for t in ts]),occ,i0,N)
def three(s,box,ts):                                                     # head-on pair, neutrinos only, one level per axis: M = P(axis 1 -> axes 2, 3)/2
    w,v=np.linalg.eigh(np.diag(2*s*(np.array(box)-box[0]))+2*np.ones((3,3))); return np.array([(1-abs((v*np.exp(-1j*w*t))@v[0])[0]**2)/2 for t in ts])
def way_C(box):                                                          # complete field: modes (i,h), six momenta, two helicities, two flavours, field charges 7 and 7
    Z=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]; md=[(i,h) for i in range(6) for h in (-1,1)]; U=[spinor(np.array(Z[i])*box,h) for i,h in md]; e1=[-h*np.linalg.norm(np.array(Z[i])*box) for i,h in md]
    am=np.array([[(U[x][0]*U[y][1]-U[x][1]*U[y][0])/2**.5 for y in range(12)] for x in range(12)]); mom=np.array([Z[i] for i,h in md]); code=mom@np.array([1,100,10000])
    sub=[m for m in range(4096) if bin(m).count('1')==7]; K={m:sum(code[x] for x in range(12) if m>>x&1) for m in sub}; by={}
    for m in sub: by.setdefault(K[m],[]).append(m)
    B=[(a,b) for a in sub for b in by.get(-K[a],())]; ix={x:i for i,x in enumerate(B)}; bel=[[bin(m&((1<<x)-1)).count('1') for x in range(12)] for m in range(4096)]; ops=[]
    for block in range(3):                                               # pairs (e,mu), (e,e), (mu,mu): V = sum of A^* A over the three
        low={}; r=array('i'); c=array('i'); v=array('d'); put=lambda j,k,z:(r.append(low.setdefault(k,len(low))),c.append(j),v.append(z.real),v.append(z.imag))
        for j,(a,b) in enumerate(B):
            if block==0:                                                 # both orders of the flavours give the same operator: weight sqrt2
                for x in range(12):
                    for y in range(12):
                        if a>>x&1 and b>>y&1: put(j,(a^1<<x)<<12|(b^1<<y),2**.5*(-1)**(bel[a][x]+bel[b][y])*am[x,y])
            else:                                                        # equal flavours: the two orders of x, y add up
                m,o=(a,b) if block==1 else (b,a)
                for x in range(12):
                    for y in range(x+1,12):
                        if m>>x&1 and m>>y&1: put(j,(m^1<<x^1<<y)<<12|o,2*(-1)**(bel[m][x]+bel[m][y]-1)*am[x,y])
        nr=len(low); del low; ops.append(sp.csr_matrix((np.frombuffer(v,complex),(np.frombuffer(r,np.int32),np.frombuffer(c,np.int32))),shape=(nr,len(B)))); del r,c,v,put
    kin=np.array([sum(e1[x] for x in range(12) if a>>x&1)+sum(e1[x] for x in range(12) if b>>x&1) for a,b in B]); sea=sum(1<<x for x,(i,h) in enumerate(md) if h>0); i0=ix[(sea|1<<md.index((0,-1)),sea|1<<md.index((1,-1)))]
    occ=np.array([[(a>>x&1)+(b>>x&1) for x in range(12)] for a,b in B],float); return ops,kin,occ,i0   # both helicities: neutrinos and antineutrinos count, as in the definition of M(t) in Section 1.2
def dyn_C(M,s,t):
    ops,kin,occ,i0=M; V=lambda y:sum((A.T@(A@y).conj()).conj() for A in ops); d=s*(kin-kin[i0]); x=np.random.default_rng(1).normal(size=len(kin))+0j
    for _ in range(30): x=V(x); vm=np.linalg.norm(x); x/=vm
    lo,hi=d.min()-1,d.max()+1.05*vm+1; c,h=(hi+lo)/2,(hi-lo)/2; f=lambda y:((d-c)*y+V(y))/h
    from scipy.special import jv
    z=h*t; n=int(z+12*z**(1/3)+30); J=jv(np.arange(n),z); a=np.zeros(len(kin),complex); a[i0]=1; b=f(a); psi=J[0]*a-2j*J[1]*b; ph=-1j
    for k in range(2,n): a,b=b,2*f(b)-a; ph*=-1j; psi+=2*ph*J[k]*b
    return frac(abs(psi)**2,occ,i0,2),abs(np.linalg.norm(psi)-1),n
CUBE=np.ones(3); UN=np.array([1,1.31,1.77]); ok=True
def check(name,c):
    global ok; ok&=bool(c); print(('pass  ' if c else 'FAIL  ')+name,flush=True)
def control(name,accepted): global ok; ok&=not accepted; print('CONTROL %s: %s'%(name,'ACCEPTED' if accepted else 'refused'),flush=True)
if __name__=='__main__':
    out={}; four=[((1,0,0),0),((-1,0,1),1),((0,1,0),0),((0,-1,-1),1)]; cross=[((1,0,0),0),((-1,0,0),1),((0,1,0),0),((0,0,1),1)]; two=[((1,0,0),0),((-1,0,0),1)]; e4=(2*np.pi)**3/4/2**.5; e2=(2*np.pi)**3/2/2**.5
    print('P/mu_nu = %.2f/eps for four neutrinos, %.2f/eps for two (cube)'%(e4,e2)); S=(1,3,10,30,100,300,1000,'inf'); d=0
    for nm,st,box in (('four',four,CUBE),('cross',cross,CUBE),('cross',cross,UN)):
        P=ball(2); MA=way_A(P,box,st); MB=way_B(P,box,st); lab=nm+(' cube' if box is CUBE else ' unequal'); print('four neutrinos, start "%s", states A %d, block B %d; moved fraction at mu_nu t = 0.5 and 2'%(lab,len(MA[1]),len(MB[1])))
        for s in S:
            b=dyn_B(MB,s,(.5,2.)); a=[dyn_A(MA,s,t) for t in (.5,2.)] if s!=1000 else b; d=max(d,abs(a-b).max()); out['%s %s'%(lab,s)]=list(b); print('  s=%-5s eps=%-9s %.8f %.8f'%(s,'0' if s=='inf' else '%.3g'%(e4/s if box is CUBE else e4/s/(1.31*1.77)),*b))
        if nm=='four': D=way_B(P,box,st,True); control('way B without the factor 1-cos agrees with way A',abs(dyn_B(D,10,(.5,))[0]-out['four cube 10'][0])<1e-3)
        out['curve '+lab]=[(s,float(dyn_B(MB,s,np.linspace(0,1,41)).max())) for s in np.geomspace(3,3e4,17)]
    check('ways A and B agree: largest difference %.1e'%d,d<1e-9)
    check('same four neutrinos, sides 1:1.31:1.77, no exact degeneracy: moved fraction 0 in the limit (%.1e)'%max(out['cross unequal inf']),max(out['cross unequal inf'])<1e-12)
    control('the same start in the cube does not move either',max(out['cross cube inf'])<1e-2)
    ts=np.linspace(0,2,41); six=[z for z in ball(1) if any(z)]; M=way_B(six,CUBE,two); f=4/9*np.sin(3*ts)**2; x=max(abs(dyn_B(M,s,ts)-f).max() for s in (1,30.,'inf')); check('two neutrinos, cube, neutrinos only: M = (4/9) sin^2(3 mu_nu t), difference %.1e'%x,x<1e-10)
    control('the law (4/9) sin^2(2 mu_nu t)',abs(dyn_B(M,30.,ts)-4/9*np.sin(2*ts)**2).max()<1e-3)
    bx=np.array([1,1.2,1.3]); M=way_B(six,bx,two); x=max(abs(dyn_B(M,s,ts)-three(s,bx,ts)).max() for s in (3.,30.,300.)); check('two neutrinos, sides unequal: three-level formula, difference %.1e'%x,x<1e-10)
    out['curve two']={str(a):[(s,float(three(s,(1,1+a,1+2*a),np.linspace(0,1,401)).max())) for s in np.geomspace(3,1e6,45)] for a in (0,.001,.01,.1)}
    big=max(three(100/a,(1,1+a,1+2*a),np.linspace(0,1,4001)).max() for a in (1e-3,1e-5)); print('sides 1:1+a:1+2a with a P/mu_nu = 100: largest moved fraction up to mu_nu t = 1: %.2e'%big); check('this small difference of the sides is enough to stop the motion',big<3e-4)
    print('complete field with antineutrinos, start of Theorem 4, mu_nu t = 0.3'); E={}
    for nm,box in (('equal',CUBE),('1:1.2:1.3',bx)):
        M=way_C(box); print('  sides',nm,'states',len(M[1]),'non-zero entries',sum(A.nnz for A in M[0]))
        for s in (50.,100.,200.):
            m,u,n=dyn_C(M,s,.3); lim=4/9*np.sin(.9)**2 if nm=='equal' else 0.; E[nm,s]=abs(m-lim); print('  s=%-4g moved %.6f  |moved-limit| %.2e  times s %.3f  norm defect %.0e terms %d'%(s,m,abs(m-lim),s*abs(m-lim),u,n),flush=True); assert u<1e-9
            out['full %s %g'%(nm,s)]=float(m)
        del M; mem()
    check('complete field, cube: the distance to (4/9) sin^2(3 mu_nu t) falls like 1/s',E['equal',200.]<.6*E['equal',100.] and E['equal',100.]<.6*E['equal',50.] and E['equal',200.]<.02)
    check('complete field, unequal sides: moved fraction falls like 1/s^2',max(s*s*E['1:1.2:1.3',s] for s in (50.,100.,200.))<100)
    control('complete field, cube: the moved fraction falls with eps as in the unequal box',out['full equal 200']<.5*out['full equal 50'])
    if len(sys.argv)>1: json.dump(out,open(sys.argv[1],'w'))
    print('peak MB %.0f'%mem()); print('RESULT ok' if ok else 'RESULT FAIL')

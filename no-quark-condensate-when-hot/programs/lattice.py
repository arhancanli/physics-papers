# Small lattices: determinant, resolvent step, one-link decoupling with true cofactors (m=0 and m>0), heating path, sign control, lattice sums.
import numpy as np, math, itertools, resource, sys
import warnings; warnings.filterwarnings('ignore',category=RuntimeWarning)   # some numpy builds warn without reason in matmul and det; results are checked for nan below
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6*(1 if sys.platform=='darwin' else 1e3)
    if m>280: print('STOP memory',m); sys.exit(3)
    return m
rng=np.random.default_rng(11)
def haar(n,N=3):
    Z=rng.normal(size=(n,N,N))+1j*rng.normal(size=(n,N,N)); Q,R=np.linalg.qr(Z); d=np.einsum('nii->ni',R); Q=Q*(d/abs(d))[:,None,:]
    return Q/np.linalg.det(Q)[:,None,None]**(1/N) if N>1 else Q
def flat(n,s):   # Haar measure as weighted samples: one eigenangle drawn with density ~ |th-pi|^(-s), so phi^s*weight is bounded
    x=np.pi*rng.random(n)**(1/(1-s))*rng.choice([-1,1],n); b=rng.random(n)*2*np.pi; z=np.stack([-np.exp(1j*x),np.exp(1j*b),-np.exp(-1j*(x+b))],1)
    a=np.stack([abs(x),np.maximum(abs(np.angle(-z[:,1])),1e-300),np.maximum(abs(np.angle(-z[:,2])),1e-300)],1); q=((1-s)*(a/np.pi)**(-s)).mean(1)
    Dl=abs((z[:,0]-z[:,1])*(z[:,1]-z[:,2])*(z[:,2]-z[:,0]))**2/6; k=haar(n); return (k*z[:,None,:])@k.conj().transpose(0,2,1),Dl/q,1/abs(2*np.sin(a/2)).min(1)
class Lat:
    def __init__(s,sides,N=3,herm=False):
        s.sides=sides; s.N=N; s.d=len(sides); s.sites=list(itertools.product(*map(range,sides))); s.ix={x:i for i,x in enumerate(s.sites)}; s.V=len(s.sites)
        s.links=[]; s.herm=herm
        for x in s.sites:
            for mu in range(s.d):
                y=list(x); y[mu]=(x[mu]+1)%sides[mu]; sg=(-1)**sum(x[:mu])*(-1 if x[mu]+1==sides[mu] else 1); s.links.append((s.ix[x],s.ix[tuple(y)],mu,sg))
        s.par=np.array([sum(x)%2 for x in s.sites]); s.lk={(a,mu):k for k,(a,b,mu,sg) in enumerate(s.links)}
    def D(s,U,gam):
        N=s.N; M=np.zeros((s.V,N,s.V,N),complex)
        for k,(a,b,mu,sg) in enumerate(s.links):
            g=sg*(gam if mu==0 else 1); M[a,:,b,:]+=g*U[k]; M[b,:,a,:]+=(1 if s.herm else -1)*g*U[k].conj().T
        return M.reshape(s.V*N,s.V*N)
    def nb(s,a,mu,e): x=list(s.sites[a]); x[mu]=(x[mu]+e)%s.sides[mu]; return s.ix[tuple(x)]
    def staples(s,U,k):   # list of (V,mu,nu): plaquette = Re tr(U_k V)
        a,b,mu,_=s.links[k]; o=[]
        for nu in range(s.d):
            if nu==mu: continue
            an=s.nb(a,nu,1); o.append((U[s.lk[b,nu]]@U[s.lk[an,mu]].conj().T@U[s.lk[a,nu]].conj().T,nu))
            am=s.nb(a,nu,-1); bm=s.nb(b,nu,-1); o.append((U[s.lk[bm,nu]].conj().T@U[s.lk[am,mu]].conj().T@U[s.lk[am,nu]],nu))
        return o
    def column(s,U,a): # holonomy from site a once around time
        h=np.eye(s.N,dtype=complex); x=a
        for _ in range(s.sides[0]): h=h@U[s.lk[x,0]]; x=s.nb(x,0,1)
        return h
def blocks(M,V,N): return M.reshape(V,N,V,N).transpose(0,2,1,3)
# 1. identities on 4^4
L=Lat((4,4,4,4)); U=haar(len(L.links)); gam=3.; D=L.D(U,gam); ev=np.linalg.eigvalsh(1j*D); G=gam*np.linalg.inv(D); Gb=blocks(G,L.V,3)
print('4^4: antihermitian %.0e, spectrum symmetric %.0e, smallest |ev| %.3f'%(abs(D+D.conj().T).max(),abs(ev+ev[::-1]).max(),abs(ev).min()))
TX=L.D(U,gam).reshape(L.V,3,L.V,3).copy(); same=np.array([[x[1:]==y[1:] for y in L.sites] for x in L.sites]); T=(TX.transpose(0,2,1,3)*same[:,:,None,None])/gam; S=TX.transpose(0,2,1,3)*(~same)[:,:,None,None]
Ti=np.linalg.inv(T.transpose(0,2,1,3).reshape(768,768)); R=Ti-Ti@(S.transpose(0,2,1,3).reshape(768,768)/gam)@G-G
la=0
for a in range(0,L.V,37):
    ph=1/abs(np.linalg.eigvals(L.column(U,a))+1).min(); x=L.sites[a]
    for t in range(4):
        b=L.ix[((x[0]+t)%4,)+x[1:]]; v=np.linalg.norm(blocks(Ti,L.V,3)[a,b],2); la=max(la,abs(v-(ph if t%2 else 0)))
print('resolvent identity %.0e; Lemma A at mu=0 %.0e; parity-equal blocks of G %.0e'%(abs(R).max(),la,abs(Gb[L.par[:,None]==L.par[None,:]]).max())); assert max(abs(R).max(),la)<1e-10
del L,U,D,G,Gb,TX,T,S,Ti,R; peak()
# 2. one-link decoupling with the true weight
def ck(s,k): g=math.gamma; return g(1-s)/(g(1-s/2+k)*g(1-s/2-k))
Cs={.9:12.7785,.4:2.0}
def test(L,gam,mu,bt,mode,s,plain=False,ns=3000):
    U=haar(len(L.links))
    k=L.lk[0,0]; z=L.ix[(1,)+(0,)*(L.d-1)]; W0=L.staples(U,k)
    if mode=='aligned':    # choose the staples equal and the rest of the column so that h=-1 type sits at the maximum of the weight
        for kk,(a,b,m,sg) in enumerate(L.links): U[kk]=np.eye(3) if m!=0 else U[kk]
        for t in range(1,L.sides[0]): U[L.lk[L.ix[(t,)+(0,)*(L.d-1)],0]]=np.eye(3)
        for x in range(1,L.sides[1]): U[L.lk[L.ix[(0,x)],0]]=np.diag([-1,-1,1.])@np.eye(3)
        W0=L.staples(U,k)
    SS=sum(v for v,_ in W0); n=L.V*3; acc=[]
    rest=np.linalg.multi_dot([U[L.lk[L.ix[(t,)+(0,)*(L.d-1)],0]] for t in range(1,L.sides[0])])
    if plain: H=haar(ns); hw=np.ones(ns); hp=1/abs(np.linalg.eigvals(H@rest)+1).min(1)
    else: H,hw,hp=flat(ns,s); H=H@rest.conj().T
    for c in range(0,ns,150):
        Uc=H[c:c+150]; M=np.repeat(L.D(U,gam)[None],len(Uc),0); a,b,_,sg=L.links[k]
        M[:,3*a:3*a+3,3*b:3*b+3]=gam*sg*Uc; M[:,3*b:3*b+3,3*a:3*a+3]=-gam*sg*Uc.conj().transpose(0,2,1)
        M+=mu*gam*np.eye(n); sgn,ld=np.linalg.slogdet(M); Gi=gam*np.linalg.inv(M)
        ph=hp[c:c+150]
        row=(abs(Gi[:,3*z:3*z+3].reshape(len(Uc),3,L.V,3))**2).sum((1,3)); w=np.exp(bt/3*np.einsum('nij,ji->n',Uc,SS).real-2*bt)*hw[c:c+150]
        acc.append((sgn,ld,ph,row,w)); 
    sgn,ld,ph,row,w=[np.concatenate(q) for q in zip(*acc)]
    assert abs(sgn-1).max()<1e-8
    W=np.exp(ld-ld.max())*w; r=[(ph**s*W).sum()/W.sum(),(ph**s*W*row.sum(1)).sum()/(W*row.sum(1)).sum()]
    q=row.sum(0); r+=[max((ph**s*W*row[:,y]).sum()/(W*row[:,y]).sum() for y in range(L.V) if q[y]>1e-12)]
    return r   # mean of phi^s with the weights det | det*Sigma_z | det*|G(z,y)|^2, worst y
L=Lat((4,4))
def C(s):
    c=[ck(s,k) for k in range(6)]; e0,e1,e2,e3,e4=3*c[0]+2*c[3],c[1]-c[2]+c[4],3*c[0],c[1]+c[4]+c[5],-c[1]+2*c[2]-c[4]+c[5]
    return max(np.linalg.eigvalsh(np.array([[e0,e1,e1],[e1,e2,e3],[e1,e3,e2]]))[-1],(9*e0-e2)/8+abs(3/8*(e4-e3/3)))-2**(1-s)
h,w,ph=flat(60000,.9); print('flattened sampling: int 1 = %.4f, int |tr U|^2 = %.4f, int phi^.9 = %.3f, largest phi^.9*weight %.1f'%(w.mean(),(w*abs(np.einsum('nii->n',h))**2).mean(),(w*ph**.9).mean(),(w*ph**.9).max())); del h,w,ph
bad=0
for s,plain in ((.9,False),(.4,False),(.4,True)):
  for bt in (0,.5,2,8):
    for mode in ('random','aligned'):
        v0=[test(L,g,0,bt,mode,s,plain) for g in (1.,3.,30.) for _ in range(3)]; v1=[test(L,g,mu,bt,mode,s,plain) for g in (1.,3.,30.) for mu in (.05,.7) for _ in range(2)]
        m0=max(max(v) for v in v0); m1=max(max(v[:2]) for v in v1); cc=max(v[2] for v in v1); lim=min(C(s)*math.exp(7*bt),3*(195/s)**s/(1-s)*(1+4*bt)**(s/2)); assert np.isfinite([m0,m1,cc]).all(); bad+=max(m0,m1)>lim
        print('s %.1f %s beta_t %4g %-8s largest mean of phi^s: m=0, det and blocks %.2f | m>0, det and row sum %.2f | allowed %.3g %s| CONTROL m>0, single blocks (not in the space) %.2f'%(s,'plain Haar' if plain else 'flattened ',bt,mode,m0,m1,lim,'VIOLATION ' if max(m0,m1)>lim else '',cc))
print('violations of the lemma:',bad); assert bad==0
peak()
# 3. heating path: gamma=xi, beta_t=beta*xi, beta_s=beta/xi on 4 x 6 (one space dimension has no plaquettes in space)
def run(beta,xi,sw=1500,th=300):
    L=Lat((4,6)); U=haar(len(L.links)); e=np.repeat(L.par==0,3); logw=lambda U:2*np.linalg.slogdet(L.D(U,xi)[np.ix_(e,~e)])[1]
    cur=logw(U); acc=0; out=[]; step=.6/math.sqrt(1+beta*xi/2)
    for it in range(sw+th):
        for k in range(len(L.links)):
            st=sum(v for v,_ in L.staples(U,k)); old=U[k].copy(); A=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); A=(A+A.conj().T)/2; A-=np.trace(A)/3*np.eye(3)
            sc=step*rng.choice([.3,1,3]); ev,Q=np.linalg.eigh(A); new=(Q*np.exp(1j*sc*ev))@Q.conj().T@old
            dS=beta*xi/3*np.trace((new-old)@st).real; U[k]=new; n=logw(U)
            if math.log(rng.random())<n-cur+dS: cur=n; acc+=1
            else: U[k]=old
        if it>=th and it%3==0:
            Gb=blocks(np.linalg.inv(L.D(U,xi)),L.V,3); q=(abs(Gb)**2).sum((2,3)); c=[np.mean([q[L.ix[t,x],L.ix[t2,(x+d)%6]] for t in range(4) for t2 in range(4) for x in range(6)]) for d in range(4)]; out.append(c)
    o=np.array(out); b=o[:len(o)//10*10].reshape(10,-1,4).mean(1); return b.mean(0),b.std(0)/3,acc/(sw+th)/len(L.links)
for beta in (1.,):
    for xi in (1,3,10,30):
        m,e,a=run(beta,xi,300,100); assert np.isfinite(m).all(); print('heating beta=%g xi=%g: <MM> averaged over times at space distance 0..3: %s (rel. errors %s) acceptance %.2f'%(beta,xi,' '.join('%.2e'%v for v in m),' '.join('%.2f'%(x/y) for x,y in zip(e,m)),a)); peak()
# 4. control: U(1) with the wrong sign of the backward hopping (hermitian D), m=0.3
for herm in (False,True):
    L=Lat((4,4),N=1,herm=herm); d=[np.linalg.det(L.D(haar(len(L.links),1),1.)+.3*np.eye(16)).real for _ in range(400)]
    print('CONTROL U(1),',('wrong sign (hermitian)' if herm else 'right sign'),': share of negative weights %.2f'%np.mean(np.array(d)<0)); assert (np.mean(np.array(d)<0)>0)==herm
# 5. lattice sums of the cold side
def JL(Nt,n,g2=1.,d=3):
    c=np.cos(2*np.pi*np.arange(n)/n); A=(c[:,None]+c[None,:]).ravel(); tot=0; Gm=g2+d
    for p0 in range(Nt):
        for c3 in (c if d==3 else [0.]):
            D=abs(g2*math.cos(2*np.pi*p0/Nt)+A+c3); r=Gm-D; ok=r>1e-9; tot+=(D[ok]/r[ok]).sum()
    return tot/Nt/n**d
for Nt,a,b,c in ((8,.7776,.0216,.714643),(4,.9748,.0177,.790551)):
    j1,j2=JL(Nt,64),JL(Nt,128); J=2*j2-j1; br=1.5*a-4*b-1.5*c
    print('N_t %d: J (L=64,128, extrapolated) %.5f %.5f %.5f certified bound %.6f | (11) %.6f  <M> >= %.4f'%(Nt,j1,j2,J,c,br/8,math.sqrt(br/4))); assert J<c
print('CONTROL two space dimensions: J at L=16,64,256: %.2f %.2f %.2f (must grow)'%tuple(JL(4,n,1.,2) for n in (16,64,256)))
for Nt,g2,lo,hi,top in ((4,1.7,.787,.986,2.25),(6,2.2,.734,.967,2.75),(8,2.4,.716,.963,3.),(12,2.5,.703,.968,3.25)):
    th=lambda g:g/(g+3); x=(th(g2)-th(1))/(th(top)-th(1)); J=lo+x*(hi-lo); d=1.5*.9748-4*.0177-1.5*J; jn=2*JL(Nt,64,g2)-JL(Nt,32,g2); print('interval N_t %d gamma^2=%.1f: J <= %.4f (numerical %.4f), bracket %.4f, <M> >= %.4f'%(Nt,g2,J,jn,d,math.sqrt(d/(g2+3))))
print('peak MB %.0f'%peak())

# Tests on exactly solved small systems for the section "Closer to one particle per site", in floating point; illustration only, no part of the proof.
# 1. second Cauchy-Schwarz inequality and improved second vector, random constants; 2. bounds for the trial states with holes and pairs against complete enumeration of 3^V configurations on regular bipartite graphs;
# 3. hypothesis of the conditional proposition: does <a_0^* a_0> decrease in U at fixed N?  4. the same at positive temperature, where it fails.  5. the components of the hard-core fold (remark on hard cores).
import numpy as np,sys,itertools,scipy.sparse as sp,scipy.sparse.linalg as sla
from math import sqrt
def basis(V,N,nmax):
    out=[]
    def rec(i,left,cur):
        if i==V-1:
            if left<=nmax: out.append(tuple(cur+[left]))
            return
        for k in range(min(left,nmax)+1): rec(i+1,left-k,cur+[k])
    if N>=0: rec(0,N,[])
    return out,{b:i for i,b in enumerate(out)}
def shiftop(V,B1,I2,x,f): # sum f(k) sqrt(k+1)|k><k+1| on site x : N -> N-1
    r=[];c=[];v=[]
    for i,b in enumerate(B1):
        if b[x]>0:
            k=b[x]-1; t=b[:x]+(k,)+b[x+1:]
            if t in I2 and f(k)!=0: r.append(I2[t]);c.append(i);v.append(f(k)*sqrt(k+1))
    return sp.csr_matrix((v,(r,c)),shape=(len(I2),len(B1)))
def bounds(tau,x0,d=3,it=6):
    q=2*d;t2=tau*tau/2;s=1-x0;z2=t2*s*s;z3=2*t2*x0*s*s;c3=q*(q-1)/2
    # tails k>=2: paths (2k+1 sites), cycles (2k sites)
    b=(q-1)**2*t2*s*s
    if b>.5: return None
    P=[(k,q*(q-1)**(2*k-1)/2*2*t2**k*x0*s**(2*k)) for k in range(2,40)];C=[(k,q*(q-1)**(2*k-2)/(2*k)*2*t2**k*s**(2*k)) for k in range(2,40)]
    tk=sum((2*k+1)*v for k,v in P)+sum(2*k*v for k,v in C);tr=sum(k*v for k,v in P)+sum(k*v for k,v in C);tx=sum(v for k,v in P)
    klo,n2lo,n3lo=0,0,0
    for _ in range(it):
        n2hi=q*z2*(1-klo);n3hi=c3*z3*(1-klo);khi=2*n2hi+3*n3hi+tk
        P2=max(0,1-2*khi+(2*n2lo+4*n3lo)/q);n2lo=q*z2*P2;n3lo=c3*z3*max(0,1-3*khi);klo=2*n2lo+3*n3lo
    P4=max(0,1-4*khi);rlo=n2lo+n3lo;rhi=n2hi+n3hi+tr
    T=x0*s*q*P2+4*q*(q-1)**2*t2*x0*s**3*P4
    xlo=x0*(1-khi)+n3lo;xhi=x0*(1-klo)+n3hi+tx
    return dict(rlo=rlo,rhi=rhi,T=T,xlo=xlo,xhi=xhi,khi=khi,klo=klo)
def graph(name):
    if name=='ring8': V=8;E=[(i,(i+1)%8) for i in range(8)]
    if name=='ring10': V=10;E=[(i,(i+1)%10) for i in range(10)]
    if name=='cube': V=8;E=[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<i^(1<<j)]
    if name=='K33': V=6;E=[(i,3+j) for i in range(3) for j in range(3)]
    if name=='K44': V=8;E=[(i,4+j) for i in range(4) for j in range(4)]
    if name=='K55': V=10;E=[(i,5+j) for i in range(5) for j in range(5)]
    if name=='K66-pm': V=12;E=[(i,6+j) for i in range(6) for j in range(6) if i!=j]
    if name=='K66': V=12;E=[(i,6+j) for i in range(6) for j in range(6)]
    nb=[[] for _ in range(V)]
    for a,b in E: nb[a].append(b);nb[b].append(a)
    return V,E,nb
def test(name,pts):
    V,E,nb=graph(name);q=len(nb[0]);d=q/2;p3=3**np.arange(V);occ=(np.arange(3**V)[:,None]//p3)%3
    nD=(occ==2).sum(1);nH=(occ==0).sum(1)
    # matchings: remove the lowest doublon x with each adjacent hole -> smaller index computed by recursion over number of doublons
    m=np.where(nD==0,1.,0.)
    for k in range(1,V//2+1):
        S=np.nonzero(nD==k)[0];x=np.argmax(occ[S]==2,axis=1)
        for a in range(V):
            T=S[x==a]
            for y in nb[a]:
                U_=T[occ[T,y]==0];m[U_]+=m[U_-p3[a]+p3[y]]
    out=-9
    for tau,x0 in pts:
        tp=tau/sqrt(2);ze=sqrt(x0/(1-x0));psi=m*tp**nD*np.where(m>0,ze**np.maximum(nH-nD,0),0.);w=psi**2;Z=w.sum();r=(w*nD).sum()/Z/V;h=(w*nH).sum()/Z/V
        kin=0
        for a,b in E:
            for x,y in ((a,b),(b,a)): # particle x->y
                I=np.nonzero((occ[:,x]>0)&(occ[:,y]<2)&(psi>0))[0];kin+=(psi[I]*np.sqrt(occ[I,x]*(occ[I,y]+1.))*psi[I-p3[x]+p3[y]]).sum()
        kin/=Z*V;b=bounds(tau,x0,d)
        if b is None: continue
        g=(4*b['rlo']/tau+b['T'])
        c=[b['rlo']-r,r-b['rhi'],b['xlo']-(h-r),(h-r)-b['xhi'],g-kin, (4*r/tau+b['T'])-kin];out=max(out,max(c))
        print('%s q%d tau %.3f x0 %.3f | r %.5f in [%.5f,%.5f] | x %.5f in [%.5f,%.5f] | kin %.5f bound %.5f | worst %.1e'%(name,q,tau,x0,r,b['rlo'],b['rhi'],h-r,b['xlo'],b['xhi'],kin,g,max(c)))
    return out

rng=np.random.default_rng(11);W={'gram':-9,'gram_down':-9,'mode':-9,'mode_nopi_minus_pi':-9,'ids':-9};cnt=0;gain=0
def run(shape,N,Us):
    global cnt,gain
    V=int(np.prod(shape));d=len(shape);S=list(itertools.product(*[range(l) for l in shape]));ix={s:i for i,s in enumerate(S)}
    nb=[[ix[tuple((s[j]+(1 if j==k else 0))%shape[j] for j in range(d))] for k in range(d)] for s in S]
    B={n:basis(V,n,99) for n in range(N-2,N+2)};L=lambda k:1. if k==0 else 0.;R=lambda k:0. if k==0 else 1.
    op={n:{'a':[shiftop(V,B[n][0],B[n-1][1],x,lambda k:1.) for x in range(V)]} for n in (N-1,N,N+1)}
    for n in (N,N+1): op[n]['L']=[shiftop(V,B[n][0],B[n-1][1],x,L) for x in range(V)];op[n]['R']=[op[n]['a'][x]-op[n]['L'][x] for x in range(V)]
    kin={}
    for n in (N-1,N,N+1):
        H=sp.csr_matrix((len(B[n][0]),)*2)
        for x in range(V):
            for y in nb[x]: h=op[n]['a'][x].T@op[n]['a'][y];H=H-h-h.T
        kin[n]=(H,np.array([sum(k*(k-1)/2 for k in b) for b in B[n][0]]))
    occ=np.array(B[N][0]);prs=[(x,nb[x][k]) for x in range(V) for k in range(d)];prs+=[(y,x) for x,y in prs]
    for U in Us:
        Hm={n:(kin[n][0]+sp.diags(U*kin[n][1])).tocsr() for n in kin}
        e0,v=sla.eigsh(Hm[N],k=1,which='SA',tol=1e-13);E=e0[0];psi=v[:,0]*np.sign(v[:,0].sum());w=psi**2;rho=N/V
        lw=[o@psi for o in op[N]['L']];rw=[o@psi for o in op[N]['R']];av=lambda F,G:np.mean([F[x]@G[y] for x,y in prs]);g1,g2,g3=av(lw,lw),av(lw,rw),av(rw,rw);h=2*g1+3*g2+g3
        D=np.where(occ==0,1,np.where(occ==1,-1,0));z=(w[:,None]*D).sum()/V;DD=np.mean([(w*D[:,x]*D[:,y]).sum() for x,y in prs])
        idx=B[N][1];f=0 # f=<F_x F_y^*>, F=sqrt2|2><0|
        for x,y in set(prs):
            m=prs.count((x,y))
            for i,b in enumerate(B[N][0]):
                if b[x]==0 and b[y]==2: c=list(b);c[x]=2;c[y]=0;f+=2*m*psi[i]*psi[idx[tuple(c)]]
        f/=len(prs)
        if z>-.05: continue
        az=-z;cnt+=1
        for ms_ in itertools.product(*[range(q) for q in shape]):
            p=[2*np.pi*m/q for m,q in zip(ms_,shape)];ph=np.array([np.exp(1j*np.dot(p,s)) for s in S])/sqrt(V);C=np.mean(np.cos(p))
            dn=lambda W_:sum(np.conj(ph[x])*W_[x] for x in range(V));up=lambda k:sum(ph[x]*(op[N+1][k][x].T@psi) for x in range(V))
            al,be=dn(lw),dn(rw);lu,ru=up('L'),up('R');A11,A22=np.vdot(al,al).real,np.vdot(be,be).real;A12=np.vdot(al,be).real;Bp,Rp=np.vdot(lu,lu).real,np.vdot(ru,ru).real
            W['ids']=max(W['ids'],abs(Bp-A11-z),abs(Rp-A22-1+z),abs(np.vdot(lu,ru).real-A12))
            W['gram']=max(W['gram'],A12**2-(A11+z)*(A22+1-z));W['gram_down']=max(W['gram_down'],A12**2-A11*A22)
            MA=(np.vdot(ru,Hm[N+1]@ru).real-E*Rp)*A11+Rp*(np.vdot(al,Hm[N-1]@al).real-E*A11);X=Rp+A12;Y=A11+A12 # for v=R_p^*psi x L_p psi: <v,Phi>=X*Y, <v,Av>=MA
            ML=2*d*h-2*d*C*(DD+f);Msum=ML*(2+1/az)-2*d*C*(1+2*az)+2*U*rho;MLb=ML # mu taken 0 in M_L only through the combination; allow M_L with mu in the allowed range:
            muv=(E-sla.eigsh(Hm[N-1],k=1,which='SA',return_eigenvectors=False)[0]) if ms_==tuple([0]*d) else muv
            MLb=max(0,-muv*z+ML);gam=A11+2*A12+A22
            for _ in range(60):
                e=rng.uniform(-1.6,.2);nu=max(e,0)+10**rng.uniform(-1,1.2);sg=rng.uniform(-1.4,.3);l=10**rng.uniform(-2,.5);t=rng.choice([0,rng.uniform(0,1.2)*(1+az)/Msum]);r=rng.uniform(0,1.);pm=max(0,-e);pi=rng.uniform(0,1)*pm
                for q_ in (0,1):
                    if q_==0: pi_,r_=0.,0.
                    else: pi_,r_=pi,r
                    s1,n1=sg+pi_*r_,nu-pi_*r_*r_
                    if n1-e<=1e-6 or e+pi_+(e-s1-l*t)**2/(n1-e)>0: continue
                    Rq=az*(n1-e)-l*t*t*MLb/az
                    if Rq<=1e-9: continue
                    Pq=az*(e-s1-l*t)-t*l*(1+az);bd=max(az*(2*s1-n1),az*e-2*t*l*(1+az)+l*t*t*Msum/az+Pq*Pq/Rq)+pi_*r_*r_*(1+az)
                    lhs=e*gam-2*sg*A12-nu*A22-l*(2*(t/A11)*X*Y-(t/A11)**2*MA);W['mode']=max(W['mode'],(lhs-bd)/(abs(lhs)+abs(bd)));gain+=q_
for sh,Ns in (((4,),(4,5,6)),((5,),(4,5,6)),((6,),(5,6)),((3,3),(7,8,9)),((2,2,2),(7,8))):
    for N in Ns: run(sh,N,(3,10,20,30,50,100,400) if len(sh)<3 else (10,30,60))
g_ok=max(v for k,v in W.items() if v>-9)<=1e-9; print('part 1: %d cases, %d instances with varpi > 0, largest violation %.1e'%(cnt,gain,max(v for v in W.values() if v>-9)),flush=True)
PT=[(.05,.05),(.05,0.),(.05,.2),(.08,.05),(.03,.1),(.12,.1),(.1,.02)];o=-9
for n in ('ring8','ring10','cube','K33','K44','K55','K66-pm'): o=max(o,test(n,PT if n in('K66-pm','cube') else PT[:3]+PT[5:6]))
o=max(o,test('K66',PT[:2]));d_ok=o<=1e-12;print('part 2: largest violation %.1e'%o,flush=True)
MM=[]
Us=[.01,.3,1,2,3,5,7,10,13,17,22,30,40,60,100,200,500,2000]
for shape,Ns in (((4,),range(2,10)),((5,),range(2,9)),((6,),range(2,8)),((7,),(3,4,5,6)),((3,3),(3,5,7,8)),((2,2,2),(3,5,6,7,8))):
    V=int(np.prod(shape));S=list(itertools.product(*[range(l) for l in shape]));ix={s:i for i,s in enumerate(S)}
    nb=[[ix[tuple((s[j]+(1 if j==k else 0))%shape[j] for j in range(len(shape)))] for k in range(len(shape))] for s in S]
    for N in Ns:
        B={m:basis(V,m,99) for m in (N-1,N)};a=[shiftop(V,B[N][0],B[N-1][1],x,lambda k:1.) for x in range(V)];n=len(B[N][0])
        if n>60000: continue
        T=sp.csr_matrix((n,n))
        for x in range(V):
            for y in nb[x]: h=a[x].T@a[y];T=T-h-h.T
        W=np.array([sum(k*(k-1)/2 for k in b) for b in B[N][0]]);v0=None;R=[]
        for U in Us:
            H=(T+sp.diags(U*W)).tocsr()
            if n<900: e,v=np.linalg.eigh(H.toarray());v=v[:,0]
            else: e,v=sla.eigsh(H,k=1,which='SA',v0=v0,tol=1e-11);v=v[:,0]
            v=v*np.sign(v.sum());v0=v;w=np.array([o@v for o in a]);G=w@w.T;R.append(G[0]);
        R=np.array(R);d=np.diff(R,axis=0);g0=R.sum(1);far=int(np.argmin(R[-1]));
        MM.append(np.diff(g0).max());print('%s N%d n0: %.3f->%.3f largest increase of gamma_0 with U: %.1e ; of <a_0^*a_y>, worst y: %.1e (y=%d)'%(shape,N,g0[0],g0[-1],np.diff(g0).max(),d[:,1:].max(),1+int(np.argmax(d[:,1:].max(0)))),flush=True)
print('part 3: %d systems, largest increase of <a_0^* a_0> with U: %.1e'%(len(MM),max(MM)),flush=True)
# positive temperature: ring with 4 sites, 2 particles
V,N=4,2;B={m:basis(V,m,99) for m in (N-1,N)};a=[shiftop(V,B[N][0],B[N-1][1],x,lambda k:1.) for x in range(V)];n=len(B[N][0]);T=sp.csr_matrix((n,n))
for x in range(V): h=a[x].T@a[(x+1)%V];T=T-h-h.T
K=np.array([sum(k*(k-1)/2 for k in b) for b in B[N][0]]);A=sum(a);O=(A.T@A).toarray()/V;up=-9
for beta in (.2,1.):
    r=[]
    for U in (0.,.05,.1,.2,.5,1.,2.,5.): e,v=np.linalg.eigh(T.toarray()+np.diag(U*K));w=np.exp(-beta*(e-e[0]));r.append(float((w*np.einsum('ij,ik,kj->j',v,O,v)).sum()/w.sum()))
    up=max(up,max(np.diff(r)));print('ring 4, N 2, beta %g: <a_0^* a_0> at U = 0 ... 5:'%beta,' '.join('%.5f'%x for x in r))
print('part 4: it can increase with U at positive temperature:',up>1e-6)
def fold_components(E,V):
    """hard-core fold: site states 0 empty, 1 P, 2 M, 3 both copies occupied; components of the hopping on the states with 2N particles and an even number of M; returns for each N the sizes and whether all states outside the largest one are alternating"""
    from scipy.sparse.csgraph import connected_components
    pw=4**np.arange(V);idx=np.arange(4**V);occ=(idx[:,None]//pw)%4;num=np.array([0,1,1,2])[occ].sum(1);even=(occ==2).sum(1)%2==0;up={0:{1:1,2:2},1:{1:3},2:{2:3},3:{}};I=[];J=[]
    for a,b in E:
        for x,y in ((a,b),(b,a)):
            for t in (1,2):            # a particle of type t hops from y to x
                for sx,u in up.items():
                    if t not in u: continue
                    for sy,v in up.items():
                        if t in v: k=np.nonzero((occ[:,x]==sx)&(occ[:,y]==v[t]))[0];I.append(k);J.append(k+(u[t]-sx)*pw[x]+(sy-v[t])*pw[y])
    lab=connected_components(sp.csr_matrix((np.ones(sum(map(len,I)),np.int8),(np.concatenate(I),np.concatenate(J))),shape=(4**V,)*2),directed=False)[1];out={}
    for N in range(1,V):
        s=np.nonzero(even&(num==2*N))[0];q,c=np.unique(lab[s],return_counts=True);big=q[np.argmax(c)];rest=s[lab[s]!=big]
        out[N]=(sorted(c.tolist(),reverse=True),all(all(occ[r,a] in (1,2) and occ[r,b] in (1,2) and occ[r,a]!=occ[r,b] for a,b in E) for r in rest))
    return out
CUBE=[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<i^(1<<j)];T33=[(3*i+j,3*((i+1)%3)+j) for i in range(3) for j in range(3)]+[(3*i+j,3*i+(j+1)%3) for i in range(3) for j in range(3)]
f_ok=True
for name,E_,V_ in (('cube',CUBE,8),('torus 3x3',T33,9)):
    r=fold_components(E_,V_);f_ok&=all(len(c)==(3 if name=='cube' and N==4 else 1) and c[1:]==[1]*(len(c)-1) and a for N,(c,a) in r.items());print('part 5: hard-core fold on the',name,'components for N = 1, 2, ...:',[c for c,_ in r.values()])
ok=f_ok and g_ok and d_ok and max(MM)<0 and len(MM)==34 and up>1e-6
print('RESULT exact_corner','OK' if ok else 'FAIL')

# Mirror theorem in a magnetic field: two ladders of 2x3 sites with random flux (they have a Hall response), exact diagonalization by particle numbers.
# Also: at neutrality without field only odd orders in W occur, and for a uniform current on a ring the third order leads, with the sign of the theorem.
import numpy as np, resource, sys
PK=1e6 if sys.platform=='darwin' else 1e3
rng=np.random.default_rng(77)
def fock(n): return {N:[s for s in range(1<<n) if bin(s).count('1')==N] for N in range(n+1)}
def hop(n,N,st,x,y):
    ix={s:i for i,s in enumerate(st)}; M=np.zeros((len(st),)*2,complex)
    for s in st:
        if s>>y&1 and not(s^(1<<y))>>x&1:
            r=s^(1<<y); sg=(-1)**(bin(s&((1<<y)-1)).count('1')+bin(r&((1<<x)-1)).count('1')); M[ix[r|1<<x],ix[s]]=sg
    return M
class Lat:
    def __init__(s,n,bonds):
        s.n,s.b=n,bonds; s.F=fock(n); s.H={N:[hop(n,N,st,x,y) for x,y in bonds] for N,st in s.F.items()}; s.d={N:np.array([[(c>>x&1)-.5 for c in st] for x in range(n)]) for N,st in s.F.items()}
    def one(s,N,t,u,V):
        h=s.d[N]; A=sum(a*T for a,T in zip(t,s.H[N])); D=u@h+np.einsum('xy,xi,yi->i',V,h,h); return A+A.conj().T+np.diag(D),[1j*(a*T-np.conj(a)*T.conj().T) for a,T in zip(t,s.H[N])]
def L(lat,t1,u1,t2,u2,V,W,beta,m,same=False):
    n=lat.n; om=2*np.pi*m/beta; Es=[];data=[]
    for N1 in range(n+1):
        h1,j1=lat.one(N1,t1,u1,V)
        for N2 in range(n+1):
            h2,j2=lat.one(N2,t2,u2,V); a,b=len(h1),len(h2); H=np.kron(h1,np.eye(b))+np.kron(np.eye(a),h2); H[np.diag_indices(a*b)]+=np.einsum('xy,xi,yj->ij',W,lat.d[N1],lat.d[N2]).ravel()
            E,U=np.linalg.eigh(H); T=U.reshape(a,b,-1)
            J1=[U.conj().T@np.einsum('ij,jbk->ibk',j,T).reshape(a*b,-1) for j in j1]; J2=J1 if same else [U.conj().T@np.einsum('ij,ajk->aik',j,T).reshape(a*b,-1) for j in j2]
            E0=E.min(); w=np.exp(-beta*(E-E0)); K=((w[None,:]-w[:,None])/(1j*om+E[:,None]-E[None,:])); Q=np.empty((len(J1),len(J2)),complex)
            for x in range(len(J1)):
                k=J1[x]*K
                for y in range(len(J2)): Q[x,y]=np.vdot(k.conj(),J2[y].T)
            Es.append(E0); data.append((E0,w.sum(),Q))
    e=min(Es); Z=sum(np.exp(-beta*(E0-e))*z for E0,z,_ in data); return sum(np.exp(-beta*(E0-e))*M for E0,_,M in data)/Z
def rep(name,M): S=(M+M.conj().T)/2; return np.linalg.eigvalsh(S)[0]/abs(M).max(),abs(M-M.T).max()/abs(M).max(),abs(M.imag).max()/abs(M).max()
B=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]; lat=Lat(6,B); good=True
def rnd():
    t=(rng.normal(size=7)+1j*rng.normal(size=7)); u=rng.normal(size=6); V=rng.normal(size=(6,6)); V=(V+V.T)/4; np.fill_diagonal(V,0); M=rng.normal(size=(6,6))*.6; return t,u,V,M.T@M,rng.uniform(.5,2),int(rng.integers(1,4))
NAME=dict(mirror='mirror pair, same field',oppfield='CONTROL opposite fields',samedens='CONTROL equal densities',attract='CONTROL attraction',single='one layer alone has a Hall part')
def show(n,c,want):
    global good; r=[]
    for i in range(c):
        t,u,V,W,b,m=rnd(); a=dict(mirror=(t,u,t,-u,V,W),oppfield=(t,u,t.conj(),-u,V,W),samedens=(t,u,t,u,V,W),attract=(t,u,t,-u,V,-W),single=(t,u,t,-u,V,W))[n]; r.append(rep(n,L(lat,*a,b,m,same=n=='single')))
    r=np.array(r); g=(r[:,0].min()>-1e-9 and r[:,1:].max()<1e-9) if want else (r[:,0].min()<-1e-4 or r[:,1].max()>1e-4); good&=g
    print(f"{'ok  ' if g else 'FAILED'} {NAME[n]} x{c}: smallest eigenvalue/max {r[:,0].min():+.1e}, antisymmetric (Hall) part {r[:,1].max():.1e}, imaginary {r[:,2].max():.1e}",flush=True)
show('mirror',5,1); show('oppfield',2,0); show('samedens',2,0); show('attract',2,0); show('single',1,0)
t,u,V,W,b,m=rnd(); t=t.real+0j; z=0*u; P,Q=L(lat,t,z,t,z,V,W,b,m),L(lat,t,z,t,z,V,-W,b,m); o=abs(P+Q).max()/abs(P).max(); P2,Q2=L(lat,t,u,t,-u,V,W,b,m),L(lat,t,u,t,-u,V,-W,b,m); o2=abs(P2+Q2).max()/abs(P2).max(); tc=t*np.exp(1j*rng.uniform(0,3,7)); P3,Q3=L(lat,tc,z,tc,z,V,W,b,m),L(lat,tc,z,tc,z,V,-W,b,m); o3=abs(P3+Q3).max()/abs(P3).max()
good&=o<1e-9 and o2>1e-4; print(f"neutral, real t: even part in W {o:.1e}, smallest eigenvalue {rep('',P)[0]:+.1e}; control away from neutrality {o2:.1e}; neutral with flux {o3:.1e}",flush=True)
R=Lat(4,[(0,1),(1,2),(2,3),(3,0)]); d=np.array([[min((i-j)%4,(j-i)%4) for j in range(4)] for i in range(4)]); V=np.where(d==1,.8,np.where(d==2,.3,0.)); W=np.where(d==0,1.,np.where(d==1,.5,.25)); J=[]
for l in(.1,.2,.4): J.append(L(R,np.ones(4)+0j,np.zeros(4),np.ones(4)+0j,np.zeros(4),V,l*W,2.,1).real.sum()/l**3)
good&=min(J)>0 and abs(J[1]/J[0]-1)<.2; print("neutral ring, uniform current: L/lambda^3 at lambda .1 .2 .4:",["%.4e"%x for x in J],"(constant = third order leads; positive = sigma12<=0)")
print(f"peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/PK:.0f} MB")
sys.exit(0 if good else 1)

# Trial states of the section "Energies": every line (rho_s, g_s, k_s) of states3d.txt and states2d.txt that the boxes use is an upper bound for the energy, up to 5*10^-6, for every U that occurs.
# trial_states.txt gives for each line the parameters of a mean-field operator of one cell.  Its lowest vector is computed in floating point and rounded to integers; ANY vector is an admissible trial state.
# From there on everything is exact: density and pair number are rational, the hopping terms are integers times square roots of integers, evaluated in ball arithmetic (Arb).
# The state is mixed with the empty state (or with a denser one) so that the density is exactly rho_s.  The energy is affine in U, so U=0 and the largest U that occurs suffice.
# usage: trial_states.py [3] [2]        types: V empty, O coherent, D dimer gas, H cube with n<=1, 2 cube with n<=2, 3 cube with n<=3, c square 3x3 with n<=2, h square 4x4 with n<=1
import sys,os,itertools,numpy as np,scipy.linalg as sl,scipy.sparse as sp,scipy.sparse.linalg as sla
from fractions import Fraction as Fr
from flint import arb,ctx
ctx.prec=100; H=os.path.dirname(os.path.abspath(__file__)); TOL=Fr(5,10**6)
TREES={3:'A0 A1 A2 A3 A4 B B9 E4 E1 C F'.split(),2:'G1 G2 G3'.split()}
AR=lambda x:arb(x.numerator)/x.denominator
RAD={1:(1,1),2:(1,2),3:(1,3),4:(2,1),6:(1,6),9:(3,1)}
class Cell:
    """one cell; sites, bonds inside, classes of sites with an outer field: (sites, number of outer pairs per cell); an outer pair joins two sites of the same class"""
    def __init__(s,n,bonds,cls,syms,nm):
        s.n,s.cls=n,cls; q=nm+1; D=q**n; pw=q**np.arange(n); occ=(np.arange(D)[:,None]//pw)%q; rep=np.full(D,D)
        for p in syms: rep=np.minimum(rep,occ[:,p]@pw)
        r,ix=np.unique(rep,return_inverse=True); s.D=len(r); s.m=np.bincount(ix); o=occ[r]; s.N=o.sum(1); s.K=(o*(o-1)//2).sum(1)
        self_T=[];cl=[[] for _ in cls]
        for a,b in bonds:
            for x,y in ((a,b),(b,a)): i=np.where((occ[:,x]>0)&(occ[:,y]<nm))[0]; self_T.append((i,i-pw[x]+pw[y],occ[i,x]*(occ[i,y]+1)))
        for c,(sites,_) in enumerate(cls):
            for x in sites: i=np.where(occ[:,x]<nm)[0]; j=i+pw[x]; cl[c]+=[(i,j,occ[i,x]+1),(j,i,occ[i,x]+1)]
        s.T,s.Tf=s.pack(self_T,ix); s.A,s.Af=zip(*[s.pack(l,ix) for l in cl])
    def pack(s,l,ix):
        I=np.concatenate([a for a,_,_ in l]);J=np.concatenate([b for _,b,_ in l]);v=np.concatenate([c for _,_,c in l]);out={}
        for t in np.unique(v):
            q,r=RAD[int(t)];k=v==t;M=sp.coo_matrix((np.full(k.sum(),q,dtype=np.int64),(ix[I[k]],ix[J[k]])),shape=(s.D,s.D)).tocsr();out[r]=M+out[r] if r in out else M
        F=sum(M*float(r)**.5 for r,M in out.items());d=sp.diags(1/np.sqrt(s.m));return {r:M.tocoo() for r,M in out.items()},(d@F@d).tocsr()
    def vector(s,U,mu,h):
        """floating point: lowest vector of U K - mu N - T - sum_c h_c A_c; as integers per configuration"""
        O=sp.diags(U*s.K-mu*s.N)-s.Tf
        for x,M in zip(h,s.Af): O=O-x*M
        if s.D<=300: v=sl.eigh(O.toarray())[1][:,0]
        else: v=sla.eigsh(O.tocsr(),1,which='SA',v0=np.sqrt(s.m)*np.exp(-1.*s.N),ncv=30,tol=1e-13)[1][:,0]
        v=np.abs(v)/np.sqrt(s.m);return [int(x) for x in np.rint(v/v.max()*2.**44)]
    def exact(s,c):
        """density, pairs (rational) and energy per site at U=0 (ball)"""
        c=np.array(c,dtype=object);Z=int((c*c*s.m.astype(object)).sum());w=lambda q:Fr(int((c*c*(s.m*q).astype(object)).sum()),Z)
        f=lambda P:sum((arb(int((c[M.row]*c[M.col]*M.data.astype(object)).sum()))*arb(r).sqrt() for r,M in P.items()),arb(0))/arb(Z)
        e=f(s.T)/2                                                      # sum over the inner bonds of <a_x^* a_y>
        for P,(sites,pairs) in zip(s.A,s.cls): phi=f(P)/(2*len(sites)); e=e+pairs*phi*phi
        return w(s.N)/s.n,w(s.K)/s.n,-2*e/s.n
def cube(nm):
    b=[(i,i^(1<<k)) for i in range(8) for k in range(3) if not i>>k&1];g=[[sum((((x^f)>>k)&1)<<p[k] for k in range(3)) for x in range(8)] for p in itertools.permutations(range(3)) for f in range(8)]
    return Cell(8,b,[(range(8),12)],g,nm)
def square(l,nm):
    i=lambda a,b:l*a+b;e=l-1;bd=[(i(a,b),i(a,b+1)) for a in range(l) for b in range(e)]+[(i(a,b),i(a+1,b)) for a in range(e) for b in range(l)];g=[]
    for f in range(8):
        p=[]
        for a in range(l):
            for b in range(l):
                x=(a,b)
                for _ in range(f%4): x=(x[1],e-x[0])
                p.append(i(*(x[::-1] if f>3 else x)))
        g.append(p)
    cor=[i(0,0),i(0,e),i(e,0),i(e,e)];ed=[i(a,b) for a in range(l) for b in range(l) if (a in (0,e))!=(b in (0,e))];return Cell(l*l,bd,[(cor,4),(ed,2*(l-2))],g,nm)
KIND={'H':lambda:cube(1),'2':lambda:cube(2),'3':lambda:cube(3),'c':lambda:square(3,2),'h':lambda:square(4,1)}
def used(d):
    U={}
    for t in TREES[d]:
        for l in open(os.path.join(H,'trees',t+'.tree')):
            w=l.split()
            if w[0]=='R': reg=int(w[1]);u=Fr(0) if reg==1 else Fr(float(w[5]));ids=w[6:8]
            elif w[0]=='L': ids=w[6:10]
            else: continue
            for i in map(int,ids): a=U.setdefault(i,[Fr(0),False]);a[0]=max(a[0],u);a[1]|=reg==1
    return U
def main(dims):
    ok=True;par={}
    for l in open(os.path.join(H,'trial_states.txt')):
        w=l.split();par[int(w[0]),int(w[1])]=(w[2],[float(x) for x in w[3:]])
    for d in dims:
        S=[[Fr(float(x)) for x in l.split()] for l in open(os.path.join(H,'states%dd.txt'%d))];fam={};num={};worst=arb(-1);bad=0
        for i,(Um,inf) in sorted(used(d).items()):
            r,g,k=S[i];t,p=par[d,i];num[t]=num.get(t,0)+1
            if inf: assert k==0 and t in 'VHh'                          # boxes that contain U = infinity use only states with at most one particle per site
            if t=='V': good=r==g==k==0;ex=arb(0)
            elif t=='O': good=True;ex=max((AR(-2*d*(r-g)+U*(r*r/2-k)) for U in (Fr(0),Um)),key=lambda x:float(x.upper()))
            elif t=='D': kk=57 if d==3 else 23;good=r==1 and 0<k and kk*k<d;ex=-4*AR(k)/AR(k/(d-kk*k)).sqrt()+AR(2*d*g)
            else:
                if t not in fam: fam[t]=KIND[t]()
                C=fam[t];rr,q,e=C.exact(C.vector(*p[:2],p[2:]));good=not inf or q==0
                if rr>=r: w=r/rr;r0=q0=Fr(0);e0=0                       # rest: empty state
                elif t in 'Hh': w=(1-r)/(1-rr);r0,q0,e0=Fr(1),Fr(0),0   # rest: one particle per site
                else: w=(2-r)/(2-rr);r0,q0,e0=Fr(2),Fr(2),-4*d          # rest: coherent state of density 2
                good&=0<w<=1 and w*rr+(1-w)*r0==r
                ex=max((AR(w)*(e+AR(U*q))+AR(1-w)*(e0+AR(U*q0))-AR(-2*d*g+U*k) for U in (Fr(0),Um)),key=lambda x:float(x.upper()))
            good=good and bool(ex<AR(TOL))
            if not good: bad+=1;print('REFUSED',d,i,t,ex)
            if float(ex.upper())>float(worst.upper()): worst=ex
        ok&=bad==0;print('d=%d: %d states used by the boxes'%(d,sum(num.values())),dict(sorted(num.items())),'refused %d'%bad,'energy above the table by at most %.2e (allowed 5e-06)'%float(worst.upper()),flush=True)
    print('RESULT trial_states','OK' if ok else 'FAIL')
if __name__=='__main__': main([int(x) for x in sys.argv[1:]] or [3,2])

# Second program for the table of the paper, by another method than world_lines_check.py.
# The other lines are described relative to the marked one (marked line always at 0, total momentum zero). A hop of the mark by e shifts
# all others by -e and gets the phase exp(ik.e). Then E exp(ik.D(t)) = <f, exp(-t(H_k-E)) f>, f = ground vector, norm 1; P(D(t)=z) is its
# Fourier sum, and E D_1^2 without mod L comes from small k (two step sizes, extrapolated). Compares with logs/reference.log.
import itertools, os, re, resource, sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
def system(L,d,N,D):
    co=list(itertools.product(range(L),repeat=d)); ix={c:i for i,c in enumerate(co)}; V=len(co)
    es=[tuple(s if j==a else 0 for j in range(d)) for a in range(d) for s in (1,-1)]; add=lambda c,e,s=1:ix[tuple((a+s*b)%L for a,b in zip(c,e))]
    nb=[[add(c,e) for e in es] for c in co]; back=[[add(c,e,-1) for c in co] for e in es]
    st=[sum(1<<p for p in c) for c in itertools.combinations(range(1,V),N-1)]; num={s:i for i,s in enumerate(st)}; n=len(st)
    pot=np.zeros(n); R=[]; C=[]; MR=[[] for _ in es]; MC=[[] for _ in es]
    for i,s in enumerate(st):
        ps=[p for p in range(1,V) if s>>p&1]; full=s|1; pot[i]=D*sum(full>>q&1 for p in ps+[0] for q in nb[p])
        for p in ps:
            for q in nb[p]:
                if not full>>q&1: R.append(i); C.append(num[s&~(1<<p)|1<<q])
        for a in range(len(es)):
            if not s>>nb[0][a]&1: MR[a].append(i); MC[a].append(num[sum(1<<back[a][p] for p in ps)])
    mat=lambda r,c:sp.csr_matrix((np.ones(len(r)),(r,c)),(n,n))
    return co,es,(sp.diags(pot)-mat(R,C)).tocsr(),[mat(r,c) for r,c in zip(MR,MC)]
def law(L,d,N,D,times):
    co,es,H0,M=system(L,d,N,D); H=H0-sum(M); n=H.shape[0]
    if n<700: w,U=np.linalg.eigh(H.toarray())
    else: w,U=sl.eigsh(H,k=1,which='SA',tol=1e-12)
    E=w[0]; f=np.abs(U[:,0]); f/=np.linalg.norm(f); one=sp.identity(n,format='csr')
    def chi(phase):
        A=(H0-sum(p*m for p,m in zip(phase,M))-E*one).tocsr(); v=f.astype(complex); s=0; out=[]
        for t in times: v=sl.expm_multiply(-(t-s)*A,v); s=t; out.append(np.vdot(f,v))
        return np.array(out)
    dot=lambda k,e:sum(a*b for a,b in zip(k,e)); X=np.array([chi([np.exp(2j*np.pi*dot(k,e)/L) for e in es]) for k in co])
    P=np.array([sum(X[j]*np.exp(-2j*np.pi*dot(k,z)/L) for j,k in enumerate(co)).real for z in co])/len(co)
    h=.02; g=lambda q:2*(1-chi([np.exp(1j*q*e[0]) for e in es]).real)/q**2
    return n,P,(4*g(h/2)-g(h))/3
ref={}; head=None
for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'logs','reference.log')):
    m=re.match(r'd=(\d+) L=(\d+) N=(\d+) D=(\S+):',x)
    if m: head=(int(m[2]),int(m[1]),int(m[3]),float(m[4]))
    m=re.match(r' +t= *(\S+) max sum u=\S+ P0=(\S+) .*ED1\^2/2t=(\S+)',x)
    if m and head: ref[head+(float(m[1]),)]=(float(m[2]),float(m[3]))
rows=bad=0
for c in [(3,3,3,0.),(3,3,3,3.),(3,3,3,-.5),(4,2,4,0.),(4,2,4,3.),(4,2,8,0.),(4,2,8,3.),(4,2,8,-.5)]:
    n,P,m2=law(*c,(1.,8.))
    for j,t in enumerate((1.,8.)):
        a,b=ref[c+(t,)]; v=m2[j]/(2*t); ok=abs(P[0,j]-a)<2e-6 and abs(v-b)<2e-5 and P[:,j].max()<=P[0,j]+1e-10 and P[:,j].min()>0 and abs(P[:,j].sum()-1)<1e-9
        rows+=1; bad+=not ok; print(f"L={c[0]} d={c[1]} N={c[2]} D={c[3]} ({n} states) t={t:.0f}: P0={P[0,j]:.6f} (first program {a:.6f}) ED1^2/2t={v:.5f} ({b:.5f}) {'ok' if ok else 'FAILED'}",flush=True)
    if peak()>280: print('STOPPED: memory'); sys.exit(3)
print(f"second program: {rows} rows, {bad} failed; peak {peak():.0f} MB; end"); sys.exit(bad>0 or rows!=16)

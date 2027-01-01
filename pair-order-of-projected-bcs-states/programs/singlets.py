# singlets.py : independent test (floating point) of the relations behind the theorem on the state with node lines, in the full space of the 2 x 2 torus
# (256 states, one direction periodic, one antiperiodic), and of the count of momenta near the node lines up to 40 x 40. Lines with C are false versions, they must fail.
import numpy as np, itertools, resource
rng=np.random.default_rng(1); L=2; V=L*L; sites=[(a,b) for a in range(L) for b in range(L)]; n=2*V; dim=1<<n
def ann(i):
    A=np.zeros((dim,dim),complex)
    for s in range(dim):
        if s>>i&1: A[s^(1<<i),s]=(-1)**bin(s&((1<<i)-1)).count('1')
    return A
idx={(x,s):2*k+(0 if s else 1) for k,x in enumerate(sites) for s in (1,0)}
c={k:ann(i) for k,i in idx.items()}; d=lambda A:A.conj().T; I=np.eye(dim)
def moms(L,tw=.5): return {(a,b):(2*np.pi*a/L,2*np.pi*(b+tw)/L) for a in range(L) for b in range(L)}
def run(tw):
    P=I.copy()
    for x in sites: P=P@(I-d(c[x,1])@c[x,1]@d(c[x,0])@c[x,0])
    p=moms(L,tw); w=lambda q,x:np.exp(1j*(p[q][0]*x[0]+p[q][1]*x[1]))/L
    up={q:sum(np.conj(w(q,x))*c[x,1] for x in sites) for q in p}; dn={q:sum(w(q,x)*c[x,0] for x in sites) for q in p}
    D=.9; xi={q:rng.normal() for q in p}; gap={q:D*(np.cos(p[q][0])-np.cos(p[q][1])) for q in p}; z=1.7
    E={q:np.hypot(xi[q],gap[q]) for q in p}; u={q:np.sqrt((1+xi[q]/E[q])/2) for q in p}; v={q:np.sign(gap[q])*np.sqrt((1-xi[q]/E[q])/2) for q in p}
    vac=np.zeros(dim,complex); vac[0]=1; Phi=vac
    for q in p: Phi=u[q]*Phi+z*v[q]*d(up[q])@d(dn[q])@Phi
    Psi=P@Phi; r={}; nr=np.linalg.norm; W=nr(Psi)**2
    put=lambda x,s:d(c[x,s])@(I-d(c[x,1-s])@c[x,1-s])
    r['anticommutation relations of the modes']=max(nr(up[q]@d(up[k])+d(up[k])@up[q]-(q==k)*I)+nr(up[q]@d(dn[k])+d(dn[k])@up[q]) for q in p for k in p)
    r['u c = z v c+']=max(nr(u[q]*up[q]@Phi-z*v[q]*d(dn[q])@Phi)+nr(u[q]*dn[q]@Phi+z*v[q]*d(up[q])@Phi) for q in p)
    psi={x:P@c[x,1]@(Phi-Psi) for x in sites}; ps2={x:P@c[x,0]@(Phi-Psi) for x in sites}; kap={x:P@c[x,0]@c[x,1]@Phi for x in sites}
    r['psi_y = put down, - put up']=max(nr(psi[x]-put(x,0)@kap[x])+nr(ps2[x]+put(x,1)@kap[x]) for x in sites)
    ph={q:sum(np.conj(w(q,x))*psi[x] for x in sites) for q in p}; ph2={q:sum(np.conj(w(q,x))*ps2[x] for x in sites) for q in p}
    r['u psi_p = -u c Psi + z v P c+ Psi']=max(nr(u[q]*ph[q]+u[q]*up[q]@Psi-z*v[q]*P@d(dn[q])@Psi) for q in p)
    a=lambda x,s:d(put(x,s)); s=lambda y,f,g:(a(y,0)@f-a(y,1)@g)/np.sqrt(2); nu=lambda y,f,g:sum(nr(a(y,t)@h)**2 for t in(0,1) for h in(f,g))
    eta=lambda x:(psi[x],ps2[x]); r['singlet at x, weight 1/4 at other sites']=max(abs(nr(s(y,*eta(x)))**2-nu(y,*eta(x))/4) for x in sites for y in sites if x!=y)
    f,g=rng.normal(size=(2,dim)); r['overlap with a singlet, excess over bound']=max(0,max((np.vdot(f,psi[y])+np.vdot(g,ps2[y])).real-nr(s(y,f,g))*np.hypot(nr(psi[y]),nr(ps2[y])) for y in sites))
    one=sum(d(c[x,1])@vac for x in sites); pol={x:(put(x,1)@one,0*Psi) for x in sites}; r['C weight 1/4 for polarised electrons']=max(abs(nr(s(y,*pol[x]))**2-nu(y,*pol[x])/4) for x in sites for y in sites if x!=y)
    Nu=sum(d(c[x,1])@c[x,1] for x in sites); eps=.6; S=[q for q in p if u[q]<eps]; A=sum((v[q]/u[q]*d(up[q])@d(dn[q]) for q in p if u[q]>=eps),0*I)
    r['order identity']=nr(Nu@Psi-z*P@A@Psi-sum((P@d(up[q])@(up[q]@Psi+ph[q]) for q in S),0*Psi)); r['C order identity without psi']=nr(Nu@Psi-z*P@A@Psi-sum((P@d(up[q])@up[q]@Psi for q in S),0*Psi))
    r['half the electrons']=nr(Nu@Psi-sum(d(c[x,0])@c[x,0] for x in sites)@Psi)
    sh=lambda q:((q[0]+L//2)%L,(q[1]+L//2)%L); half=[q for q in p if q[0]<L//2]; X=vac
    for q in half: X=d(up[q]+up[sh(q)])@d(dn[q]-dn[sh(q)])@X/2
    r['X has no double site']=nr(P@X-X); amp=np.prod([(v[q]*u[sh(q)]-u[q]*v[sh(q)])*z/2 for q in half]); r['amplitude at half filling']=abs(abs(np.vdot(X,Phi))-abs(amp))
    return r
ok=True
for k,x in run(.5).items():
    good=x>1e-3 if k[:2]=='C ' else x<1e-10; ok&=good; print(f'{k:42s} {x:.1e}','' if good else 'FAILED')
for L in(2,4,10,40):
    a=np.array(list(moms(L).values())); D=abs(np.cos(a[:,0])-np.cos(a[:,1])); dev=abs(np.log(D).sum()-L*np.log(4)+L*L*np.log(2)); cnt=all((D<=t).sum()<=L*L*np.log(4)/np.log(2/t) for t in(1e-3,.01,.1,.5)); ok&=dev<1e-9 and cnt
    q=np.sort(D)/2; w4=(np.arange(1,L*L+1)/(4*np.sqrt(q)*L*L)).max(); ok&=w4<=1   # the count 4 sqrt(eps/lambda) V, tested at every jump
    print(f'{L} x {L}: log of the product of |cos p1 - cos p2| minus (L log 4 - V log 2): {dev:.1e}; count of momenta below its bound: {cnt}; count divided by 4 sqrt(eps/lambda) V at most {w4:.3f}')
a=np.array(list(moms(4,0.).values())); m=abs(np.cos(a[:,0])-np.cos(a[:,1])).min(); ok&=m<1e-12; print('C both directions periodic: least |cos p1 - cos p2|',f'{m:.1e}','(0: a momentum on a node line)')
assert ok; print('passed, peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))

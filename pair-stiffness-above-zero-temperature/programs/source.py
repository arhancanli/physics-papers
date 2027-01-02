# Lemma 3: a pair source with memory in imaginary time against an operator.
# (1) identity (11) for a static pair O_1, O_2 and a third operator, random matrices that do not commute.
# (2) second order in the source: each term grows like the square of the number of sites where the system is ordered, the difference like the number of sites.
from common import *
rng=np.random.default_rng(5)
def rh(n): x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); return (x+x.conj().T)/2
n=6; beta=1.3; e,U=np.linalg.eigh(rh(n)*.6); O=[rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)) for _ in range(3)]; u=e[:,None]-e[None,:]   # all in the eigenbasis of H
al=np.exp(-u*u); f0=np.where(abs(u)<1e-12,0,(1-al)/np.where(abs(u)<1e-12,1,u)); EX=lambda s:np.exp(-s*e)
def tr(ops):                                                                  # Tr T{prod O(tau)} e^{-beta H}; ops = [(O,tau)], equal times keep the given order
    ops=sorted(ops,key=lambda a:-a[1]); M=np.diag(EX(beta-ops[0][1])).astype(complex)
    for i,(o,s) in enumerate(ops): M=M@o*EX(s-(ops[i+1][1] if i+1<len(ops) else 0))[None,:]
    return np.trace(M)
xs,ws=np.polynomial.legendre.leggauss(20)
def integ(f,a,b): h=(b-a)/2; return sum(w*h*f(a+h*(x+1)) for x,w in zip(xs,ws)) if b>a else 0
com=lambda a,b:a@b-b@a
def two(o1,o2,X): return integ(lambda s1:integ(lambda s2:tr([(o1,s1),(o2,s2),(X,0.)]),0,s1)+integ(lambda s2:tr([(o1,s1),(o2,s2),(X,0.)]),s1,beta),0,beta)/beta
left=two(O[0],O[1],O[2]); B=O[1]*f0
Y=-com(B,O[0])*1.+0j                                                          # from [H,B]: contact with O_1, prefactor (1/beta)*... time integral below
Y=Y/beta+integ(lambda r:(O[1]*al*np.exp(r*u))@O[0],0,beta/2)/beta+integ(lambda r:O[0]@(O[1]*al*np.exp(r*u)),-beta/2,0)/beta
loc=integ(lambda s:tr([(Y,s),(O[2],0.)]),0,beta)
ct=-integ(lambda s:tr([(O[0],s),(com(B,O[2]),0.)]),0,beta)/beta
def wrap(s1):
    a=integ(lambda r:tr([(O[0],s1),(com(O[1]*al*np.exp((s1+r-beta)*u),O[2]),0.)]),max(beta-s1,0),beta/2) if beta-s1<beta/2 else 0
    b=integ(lambda r:tr([(O[0],s1),(com(O[1]*al*np.exp((s1+r)*u),O[2]),0.)]),-beta/2,-s1) if s1<beta/2 else 0
    return a-b
ct+=(integ(wrap,0,beta/2)+integ(wrap,beta/2,beta))/beta
check(abs(left-loc-ct)<1e-9*abs(left),"identity (11): source minus operator = contact terms, difference %.1e of %.3f"%(abs(left-loc-ct),abs(left-loc)))
check(abs(left-loc)>1e-3*abs(left),"control, must fail: without contact terms, difference %.3f"%abs(left-loc))
def second(N,bonds,lam,beta,pairs):                                           # one group, spins 1/2, all c=1; pairs = [(x,y,multiplicity)]
    S=splus(1); sp=[site(S,x,N) for x in range(N)]; H=np.zeros((2**N,)*2)
    for x,y in bonds: h=sp[x]@sp[y].T; H-=lam/2*(h+h.T)
    e,U=np.linalg.eigh(H); w=e[:,None]-e[None,:]; p=np.exp(-beta*(e-e[0])); p/=p.sum(); x=beta*w/2; z=abs(x)<1e-9; x1=np.where(z,1.,x)
    kp=np.where(z,1.,np.sinh(x)/x1)**2; duh=np.where(z,np.broadcast_to(p,w.shape),(p[None,:]-p[:,None])/(2*x1)); need={q for a,b,_ in pairs for q in (a,b)}
    m={q:(U.T@sp[q].T@U) for q in need}; del sp,H; st=op=0.
    g,gw=np.polynomial.legendre.leggauss(28); D=[p[None,:]*np.exp(-(s+1)/2*beta*w) for s in g[:14]]                     # the two halves of the circle give the same sum over pairs
    for a,b,k in pairs:
        q=m[a]*m[b]; st+=k*np.sum(duh*q)**2
        for s,W in zip(g,gw): T=p[None,:]*np.exp(-(s+1)/2*beta*w); op+=k*W/2*np.sum(T*q)*np.sum(T*kp*q)
        peak()
    return beta**2*st,beta**2*op
for name,Ns,bd,lam in (("every site coupled to every other",(4,6,8,9),lambda N:[(i,j) for i in range(N) for j in range(i)],lambda N:2./N),("ring",(4,6,8),lambda N:[(i,(i+1)%N) for i in range(N)],lambda N:1.)):
    r=[]
    for N in Ns:
        ps=[(0,0,N),(0,1,N*(N-1))] if name[0]=='e' else [(0,y,N) for y in range(N)]; r.append((N,)+second(N,bd(N),lam(N),3.,ps))
    d=[(b-a)/N for N,a,b in r]; g=[a/N for N,a,b in r]
    check(max(map(abs,d))<1.3*abs(d[0])+.02 and (name[0]=='r' or g[-1]>1.5*g[0]),"%s: second order per site %s%s, source minus operator per site %s stays bounded (N = %s)"%(name,["%.3f"%x for x in g]," grows" if name[0]=="e" else "",["%.4f"%-x for x in d],list(Ns)))
end()

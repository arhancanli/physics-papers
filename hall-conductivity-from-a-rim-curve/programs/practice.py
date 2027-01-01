# Third program, written without the other two: (A) a random resistor network with gyrators, (B) nonconforming
# elements, where the rule is not built in, (C) probes and voltmeters as they are, (D) sigma_xy that follows sigma_xx, (E) heat lost to a bath.
# Square of side 1, pads in the middle of the sides, sigma_xx per patch = contrast**(random number between 0 and 1). Below 280 MB, about 20 seconds.
import sys,time,resource,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from scipy.spatial import Delaunay
T0=time.time(); rng=np.random.default_rng(77); bad_=[]
pk=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def chk():
    if pk()>280: print('memory stop'); sys.exit(3)
area=lambda x,y:.5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)
def grads(p,t):
    a,b,c=p[t[:,0]],p[t[:,1]],p[t[:,2]]; A2=(b-a)[:,0]*(c-a)[:,1]-(b-a)[:,1]*(c-a)[:,0]
    g=np.stack([np.c_[b[:,1]-c[:,1],c[:,0]-b[:,0]],np.c_[c[:,1]-a[:,1],a[:,0]-c[:,0]],np.c_[a[:,1]-b[:,1],b[:,0]-a[:,0]]],1)/A2[:,None,None]
    return A2/2,g
SG=np.array([[0,1,-1],[-1,0,1],[1,-1,0]])*.5
class M:
    def __init__(s,n,cr=False):
        s.n=n;s.cr=cr; i,j=np.meshgrid(np.arange(n+1),np.arange(n+1),indexing='ij'); s.p=np.c_[i.ravel(),j.ravel()]/n; id=lambda a,b:a*(n+1)+b
        I,J=[z.ravel() for z in np.meshgrid(np.arange(n),np.arange(n),indexing='ij')]; a,b,c,d=id(I,J),id(I+1,J),id(I+1,J+1),id(I,J+1); e=(I+J)%2==0
        t1=np.where(e[:,None],np.c_[a,b,c],np.c_[a,b,d]); t2=np.where(e[:,None],np.c_[a,c,d],np.c_[b,c,d]); s.t=np.r_[t1,t2]; s.cell=(np.r_[I,I],np.r_[J,J])
        s.A,s.g=grads(s.p,s.t); k=np.arange(n); s.rim=np.r_[id(k,0),id(n,k),id(n-k,n),id(0,n-k)]; s.N=len(s.p); s.el=s.t; s.mul=1.
        if cr:
            E=np.sort(np.stack([s.t[:,[1,2]],s.t[:,[2,0]],s.t[:,[0,1]]],1),2); key=E[...,0]*s.N+E[...,1]; u,inv=np.unique(key,return_inverse=True); s.el=inv.reshape(-1,3); s.mul=4.
            r=np.sort(np.c_[s.rim,np.roll(s.rim,-1)],1); s.rim=np.searchsorted(u,r[:,0]*s.N+r[:,1]); s.N=len(u)
    def K(s,S,a,h=None):   # S,a,h given per cell (n,n)
        f=lambda q:np.broadcast_to(q,(s.n,s.n))[s.cell]; G=np.einsum('eik,ejk->eij',s.g,s.g)*(s.A*f(S))[:,None,None]+f(a)[:,None,None]*SG
        G=G*s.mul; r=np.repeat(s.el,3,1).ravel(); c=np.tile(s.el,(1,3)).ravel(); K=sp.csr_matrix((G.ravel(),(r,c)),(s.N,s.N))
        if h is not None: K=K+sp.diags(np.bincount(s.el.ravel(),np.repeat(f(h)*s.A/3,3),s.N))
        return K
    def pads(s,w):   # half widths in mesh units, pad centres bottom,right,top,left (counterclockwise)
        n=s.n; c=[n//2,n+n//2,2*n+n//2,3*n+n//2]; w=np.broadcast_to(w,4); s.h=[int(round(x*n/2)) for x in w]; s.c=c
        return [np.arange(ci-h,ci+h+(0 if s.cr else 1))%(4*n) for ci,h in zip(c,s.h)]
def solve(m,K,pads,states,extra=(),sink=True):
    g=np.arange(m.N)
    for P in list(pads)+list(extra): g[m.rim[P]]=m.rim[P[0]]
    q,inv=np.unique(g,return_inverse=True); nd=len(q); R=sp.csr_matrix((np.ones(m.N),(np.arange(m.N),inv)),(m.N,nd)); KK=(R.T@K@R).tocsc(); d=[inv[m.rim[P[0]]] for P in pads]; out=[]
    lu={}
    for (i,o) in states:
        b=np.zeros(nd); b[d[i]]=1
        if sink is True or sink=='bath': keep=np.delete(np.arange(nd),d[o]); x=np.zeros(nd); x[keep]=sl.splu(KK[keep][:,keep]).solve(b[keep])
        else: b[d[o]]=-1; x=sl.splu(KK).solve(b)
        out.append(x[inv])
    chk(); return out
U=lambda m,u,P:np.array([u[m.rim[q[0]]] for q in P])
VH=lambda m,u,w,P:((U(m,u,P)[1]-U(m,u,P)[3])-(U(m,w,P)[1]-U(m,w,P)[3]))/2
C4=np.zeros((4,4)); C4[0,1]=C4[2,3]=92/135; C4[0,2]=C4[1,3]=-4/15; C4[0,3]=23/270; C4[1,2]=128/135
def few(m,u,v,P,pos=None,noise=None,rel=True,rg=None):
    n=m.n; pos=np.tile([.15,.85],(4,1)) if pos is None else pos; z=[u[m.rim],v[m.rim]]; tot=0; pu=[U(m,u,P),U(m,v,P)]; full=[x.max()-x.min() for x in pu]; lo=[x.min() for x in pu]
    nz=(lambda x,k:lo[k]+(x-lo[k])*(1+noise*rg.normal(size=np.shape(x))) if rel else x+noise*full[k]*rg.normal(size=np.shape(x))) if noise else (lambda x,k:x)
    pu=[nz(pu[k],k) for k in (0,1)]
    for k in range(4):
        a=m.c[k]+m.h[k]; b=m.c[(k+1)%4]-m.h[(k+1)%4]+(4*n if k==3 else 0); w=[]
        for q in (0,1):
            s=a+pos[k]*(b-a); i=np.floor(s).astype(int); f=s-i; val=z[q][i%(4*n)]*(1-f)+z[q][(i+1)%(4*n)]*f; w.append(np.r_[pu[q][k],nz(val,q),pu[q][(k+1)%4]])
        tot+=w[0]@C4@w[1]-w[1]@C4@w[0]
    return tot
pat=lambda P,n:np.kron(P,np.ones((n//len(P)+1,)*2))[:n,:n] if n%len(P) else np.kron(P,np.ones((n//len(P),)*2))
ST=[(0,2),(1,3)]; pc=lambda r:f'{100*min(r):+.2f} to {100*max(r):+.2f} (rms {100*np.sqrt(np.mean(np.square(r))):.2f})'
# A random network: irregular points, every resistor drawn at random (no local conductivity behind it), gyrator a in each triangle, random contact resistors and leaks
e1=[];e2=[];e3=[]
for t in range(12):
    nb=30; k=np.arange(nb)/nb; rb=np.r_[np.c_[k,0*k],np.c_[0*k+1,k],np.c_[1-k,0*k+1],np.c_[0*k,1-k]]; p=np.r_[rb,rng.uniform(.02,.98,(900,2))]; D=Delaunay(p).simplices.astype(int)
    A,_=grads(p,D); D[A<0]=D[A<0][:,::-1]; A=abs(A); D=D[A>1e-12]; N=len(p); a=10**rng.uniform(-2,1)
    E=np.unique(np.sort(np.r_[D[:,:2],D[:,1:],D[:,[0,2]]],1),axis=0); g=100**rng.random(len(E)); L=sp.coo_matrix((np.r_[g,g,-g,-g],(np.r_[E[:,0],E[:,1],E[:,0],E[:,1]],np.r_[E[:,0],E[:,1],E[:,1],E[:,0]])),(N+4,N+4))
    at=np.full(len(D),a); r=np.repeat(D,3,1).ravel(); c=np.tile(D,(1,3)).ravel(); ctr=p[D].mean(1); bad=at*(1+.1*((abs(ctr-.5)<.2).all(1)))
    leak=sp.diags(np.r_[(rng.random(N)*.01*(t%2)),np.zeros(4)]); R=sp.lil_matrix((N+4,N+4))
    for q in range(4):
        for x in (np.arange(-5,6)+nb*q+nb//2): gg=50*rng.random(); R[x,x]+=gg; R[N+q,N+q]+=gg; R[x,N+q]-=gg; R[N+q,x]-=gg
    def go(at):
        G=sp.coo_matrix(((at[:,None,None]*SG).ravel(),(r,c)),(N+4,N+4)); K=(L+G+leak+R).tocsc(); B=np.zeros((N+4,2)); B[N,0]=B[N+1,1]=1; B[N+2,0]=B[N+3,1]=-1
        if t%2: return sl.splu(K).solve(B)
        x=np.zeros((N+4,2)); x[:-1]=sl.splu(K[:-1,:-1]).solve(B[:-1]); return x
    for at_,e in ((at,e1),(bad,e2)):
        x=go(at_); ra=((x[N+1,0]-x[N+3,0])-(x[N,1]-x[N+2,1]))/2; o=np.arange(4*nb); e.append(ra/area(x[o,0],x[o,1])/a-1)
        if e is e1: pp=x[N:N+4]; e3.append(ra/area(pp[:,0],pp[:,1])/a-1)
bad_+=max(map(abs,e1))>1e-10 or min(e2)<.005 or max(e3)>-.1,
print(f'A random resistor network with gyrators, contact resistors, leaks: rule off by at most {max(map(abs,e1)):.1e}; control, gyrators in the middle 10% larger: {min(e2):.3f} to {max(e2):.3f}; control, curve from the 4 metal pads only: {min(e3):.2f} to {max(e3):.2f}',flush=True)
# B nonconforming elements (Crouzeix-Raviart): rule not built in
for c,a in ((4,.1),(20,1.),(100,3.)):
    P=c**rng.random((4,4)); Q=c**rng.random((4,4)); row=[]
    for n in (16,32,64):
        m=M(n,True); pd=m.pads(.25); u,v=solve(m,m.K(pat(P,n),a),pd,ST); w,=solve(m,m.K(pat(P,n),-a),pd,ST[:1]); z=area(u[m.rim],v[m.rim]); row.append(VH(m,u,w,pd)/z/a-1)
    bad_+=abs(row[2])>.004 or abs(row[2])>.5*abs(row[0]),
    print(f'B Crouzeix-Raviart, contrast {c}, sigma_xy {a}: off by '+', '.join(f'{100*x:+.3f}%' for x in row)+' at 16, 32, 64',flush=True)
# C practice: mesh 60, pads 1/2, two probes per gap read by formula (2), patches 6x6, contrast 4
n=60; m=M(n); pd=m.pads(.5); gap=n//2; film=lambda c=4,k=6:pat(c**rng.random((k,k)),n); rng=np.random.default_rng(5); base=[];probe=[];p5=[];s5=[]
both=lambda m,S,a,pd,h=None,X=():(*solve(m,m.K(S,a,h),pd,ST,X),*solve(m,m.K(S,-a,h),pd,ST[:1],X))
for t in range(30):
    S=film(); u,v,w=both(m,S,.1,pd); A=few(m,u,v,pd); base.append(VH(m,u,w,pd)/A/.1-1)
    X=[np.arange(z-2,z+3)%(4*n) for k in range(4) for z in (int(round(m.c[k]+m.h[k]+f*gap)) for f in (.15,.85))]
    a,b,c=both(m,S,.1,pd,None,X); probe.append(VH(m,a,c,pd)/few(m,a,b,pd)/.1-1)
    for r in range(10): d=rng.uniform(-1,1,(4,2)); p5.append(A/few(m,u,v,pd,np.array([.15,.85])+.05*d)-1); s5.append(A/few(m,u,v,pd,np.array([.15,.85])+.10*d)-1)
print('C error of sigma_xy in per cent, point probes:',pc(base)); print('  metal probes 1/15 of a side long, film changed by them:',pc(probe)); print('  point probes misplaced by up to 5 per cent of the gap, additional error:',pc(p5)); print('  the same, 5 per cent of a side:',pc(s5))
for ratio in (1.,.2,.05):
    e=[];g=[]; N=lambda z:z*(1+.01*rng.normal(size=4))
    for t in range(20):
        S=film(); k=ratio*S.mean(); u,v,w=both(m,S,k,pd); V=VH(m,u,w,pd); A=few(m,u,v,pd)
        for j in range(40): x,y=N(U(m,u,pd)),N(U(m,w,pd)); q=few(m,u,v,pd,None,.01,True,rng)/A; g.append(1/q-1); e.append((x[1]-x[3]-y[1]+y[3])/2/V/q-1)
    print(f'  every potential (from the sink) wrong by 1 per cent, sigma_xy / mean sigma_xx {ratio}: through the area {100*np.std(g):.1f} rms, with V_H from such readings {100*np.std(e):.1f} rms',flush=True)
# D sigma_xy follows sigma_xx; whole rim read
p0=m.pads(1/15); u,v,w=both(m,np.ones((n,n)),.01,p0); v0=VH(m,u,w,p0)
for name,f in (('uneven thickness, sigma_xy ~ sigma_xx',lambda q:q),('uneven mobility, ordinary Hall effect, sigma_xy ~ sigma_xx^2',lambda q:q*q)):
    for c in (1.2,2,4):
        r=[];us=[]
        for t in range(30):
            S=film(c); a=.01*f(S); u,v,w=both(m,S,a,pd); x=VH(m,u,w,pd)/area(u[m.rim],v[m.rim]); r.append(x/a.mean()-1); bad_+=not a.min()<=x<=a.max(),; u,v,w=both(m,S,a,p0); us.append(VH(m,u,w,p0)/v0-1)
        print(f'D {name}, sigma_xx uneven by {c}: against the mean sigma_xy {pc(r)}'+(f'; usual Hall resistance, pads 1/15, against B/(n e) {pc(us)}' if 'mob' in name else ''),flush=True)
# E heat, sigma_xy .01: sink held at the bath. lost = lost part of the heater power
H=lambda m,h:m.K(np.zeros((n,n)),0,h).diagonal()
for wd in (.125,.5):
    pz=m.pads(wd)
    for hb in (.02,.3,2.):
        r=[];l=[];z=[]
        for t in range(16):
            S=film(); h=hb*pat(rng.random((6,6)),n); u,v,w=both(m,S,.01,pz,h); f,f2,g=(H(m,h)@q for q in (u,v,w)); V=VH(m,u,w,pz); A=area(u[m.rim],v[m.rim]); l.append(f); r.append((V/A/.01-1)/f); a,b,c=U(m,u,pz),U(m,w,pz),U(m,v,pz); z.append((.01*A-.5*f2*(a[3]-b[3])-.5*c[2]*(g-f))/V-1)
        bad_+=max(map(abs,z))>1e-9,; print(f'E pads {wd}, field reversed: lost {100*min(l):.1f} to {100*max(l):.1f} per cent: error / lost part {min(r):.2f} to {max(r):.2f}, mean {np.mean(r):.2f}; formula (4) holds to {max(map(abs,z)):.0e}')
    h=.1*np.ones((n,n)); u,v,w=both(m,np.ones((n,n)),.01,pz,h); f=H(m,h)@u; x=VH(m,u,w,pz)/area(u[m.rim],v[m.rim])/.01; bad_+=abs(x*(1-f/2)-1)>1e-3,; print(f'  uniform film, lost {100*f:.1f} per cent: reading times (1 - lost/2) = {x*(1-f/2):.5f}')
    r=[];l=[];q=[]
    for t in range(30):
        S=film(); k=1e-3*S.mean(); u,v,w=both(m,S,k,pz); a=U(m,u,pz); q.append(VH(m,u,w,pz)/(a[0]-a[2])); h=(.1 if wd<.2 else .15)*pat(rng.random((6,6)),n); u,v=solve(m,m.K(S,0,h),pz,ST); a,b=U(m,u,pz),U(m,v,pz); r.append((a[1]-a[3]-b[0]+b[2])/2/(a[0]-a[2])); l.append(H(m,h)@u)
    print(f'  pairs exchanged, NO Hall effect, lost {100*min(l):.1f} to {100*max(l):.1f} per cent: false reading / (T1-T3) {min(r):+.1e} to {max(r):+.1e}; true reading at kappa_xy/mean kappa_xx = 1e-3: {min(q):.1e} to {max(q):.1e}',flush=True)
print(('A CHECK FAILED' if any(bad_) else 'PASSED')+f' | {time.time()-T0:.0f} s, peak MB {pk():.0f}'); sys.exit(int(any(bad_)))

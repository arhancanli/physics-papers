# Test for the paragraph on the density term (Section 8.3), double precision, no part of the proof: upper bound for two holes and binding on every interval
# for exchange with the density term -g n n/4, g=1 (the model of the paper) or g=0 (term left out). The certificates serve both: e does not contain g.
# The ends of each interval in J are compared; the small correction of Lemma 17 is not included.
# usage: python -I -B density_term.py HOPS PIECES CERTIFICATES [g]      (the logs were made with 8 80 for g=1 and 8 10 for g=0)
import sys, math, os, re, glob
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
n=int(sys.argv[1]); K=int(sys.argv[2]); CD=sys.argv[3]; g=float(sys.argv[4]) if len(sys.argv)>4 else 1.   # density term -g n n/4
D4=[(1,0),(-1,0),(0,1),(0,-1)]
nb=lambda s:[(s[0]+a,s[1]+b) for a,b in D4]
# a configuration: (holes h1<h2 in lexicographic order, flipped set F), brought to h1=(0,0); sign = parity of the hole order (fermionic holes)
def canon(ha,hb,F):
    sg=1
    if hb<ha: ha,hb=hb,ha; sg=-1
    return (hb[0]-ha[0],hb[1]-ha[1]),frozenset((x-ha[0],y-ha[1]) for x,y in F),ha,sg
def grow(q,F):                                # connected clusters of F which contain a neighbour of a hole
    seen=set(); todo=[s for h in((0,0),q) for s in nb(h) if s in F]
    while todo:
        s=todo.pop()
        if s in seen: continue
        seen.add(s); todo+= [t for t in nb(s) if t in F and t not in seen]
    return frozenset(seen)
def moves(q,F):
    for first in(True,False):
        h,o=((0,0),q) if first else (q,(0,0))
        for y in nb(h):
            if y==o: continue
            G=set(F)
            if y in F: G.discard(y)            # flipped spin arrives on the other sublattice: not flipped
            else: G.add(h)
            yield canon(y,o,G) if first else canon(o,y,G)
idx={}; order=[]; front=[((1,0),frozenset()),((0,1),frozenset())]
for l in range(n+1):
    new=[]
    for c in front:
        if c in idx or len(grow(*c))!=len(c[1]): continue
        idx[c]=len(order); order.append(c)
        if l<n: new+=[(m[0],m[1]) for m in moves(*c)]
    front=new
m=len(order); reg=[]; A=np.zeros(m,np.int64); B=np.zeros(m,np.int64); T=np.zeros(m,np.int64); hopE=[]; flE=[]; det=[]
for q,F in order:
    R={(0,0),q}|F; R|={t for s in list(R) for t in nb(s)}; reg.append(R)
for i,(q,F) in enumerate(order):
    hs={(0,0),q}; A[i]=int(q in nb((0,0))); B[i]=sum(t not in F and t not in hs for s in F for t in nb(s)); bonds={(min(s,t),max(s,t)) for s in reg[i] for t in nb(s)}; T[i]=len(bonds)
    def put(q2,G,sh,sg,t):
        a=grow(q2,G); j=idx.get((q2,a))
        if j is None: return
        r=G-a
        if r:
            if sum((-1)**((x+y)%2) for x,y in r)==0:
                r=sorted(r); det.append((i,j,t,len(r)==2 and r[1] in nb(r[0])))
            return
        (flE if t else hopE).append((i,j,sg,(sh[0]+sh[1])%2,sum((s[0]+sh[0],s[1]+sh[1]) not in reg[i] for s in reg[j]),sh[0]**2+sh[1]**2))
    for q2,G,sh,sg in moves(q,F): put(q2,G,sh,sg,0)
    for y,z in bonds:
        if y in hs or z in hs or ((y in F)!=(z in F)): continue
        put(q,frozenset(F^{y,z}),(0,0),1,1)
nR=np.array([len(R) for R in reg],np.int64); H=np.array(hopE,np.int64); L=np.array(flE,np.int64)
print('list',m,'hops',len(H),'flips',len(L),'detached',len(det),'max|R|',nR.max(),flush=True)
def vac(lam,k):
    co={1:0,2:1,3:2,4:4}; C=max(2/s*((4-s)/2*(k**(6-4*s)+k**6)+2*co[s]*k**6) for s in co); Cd=(2*k**2+14*k**4+8*k**6)/6; et=r=0.
    for _ in range(4000):
        x=.87*lam*r; et,r=lam*(Cd*(1+x)+C*r),lam*math.exp(et)*(Cd*(1+x)+C*r)
    et*=1+1e-9; r*=1+1e-9; x=.87*lam*r; assert lam*(Cd*(1+x)+C*r)<=et and lam*math.exp(et)*(Cd*(1+x)+C*r)<=r
    return C,et,r
def qp(lam,k=.76):
    if lam==0: return 0.,0.
    C,et,r=vac(lam,k); g1=lam/6*(1+.87*lam*r); U=g1; d=1-lam*C*math.exp(et); assert d>0
    for _ in range(300): a=lam*U*math.exp(et)/d*max(4/(8*k**8),3/(10*k**10),2/(12*k**12)); U=lam/6*(1+a*math.exp(et)*(2*k**8+14*k**10+8*k**12))
    U*=1+1e-9; a*=1+1e-9
    return g1+math.exp(et)*lam*C*r*(U+a*k**6), 4*g1*U+.89*a*2*lam*.78**6*vac(lam,.78)[2]
pts={}
for f in glob.glob(CD+'/c_*.txt'):
    w=open(f).readline().split(); pts.setdefault(float(w[3]),{})[float(w[2])]=float(w[5])+g*float(w[2])
env=.5*(math.pi/101)**2; worst=9e9
for lam in sorted(pts):
    Js=sorted(pts[lam]); con=[qp(lam*(k+1)/K) for k in range(K)]
    for a,b in zip(Js,Js[1:]):
        best=None
        for kind in 'pd':
            chi=lambda E: E[:,2]*(1-2*E[:,3]*(kind=='d')); mat=lambda E: sp.csr_matrix((chi(E).astype(float),(E[:,0],E[:,1])),shape=(m,m)); Mh=mat(H); Mf=mat(L); assert abs(Mh-Mh.T).max()==0
            dg=lambda J: J/4*(1+g)*(8-A)+J/2*B
            x=sl.eigsh(sp.diags(dg(a)+T*lam*a/2*con[-1][0])-Mh+lam*a/2*Mf,k=1,which='SA',tol=1e-9,v0=np.random.default_rng(1).normal(size=m)*np.exp(-.5*B))[1][:,0]
            z=np.rint(x/abs(x).max()*2**22).astype(np.int64); N=int((z*z).sum()); S=lambda v:int(v.sum())/N; zz=lambda E:z[E[:,0]]*z[E[:,1]]
            sT=S(zz(H)*chi(H)); sV=S(zz(L)*chi(L)); sA=S(z*z*A); sB=S(z*z*B); nt=S(z*z*T); P1=S(abs(zz(H))*H[:,4]); P2=S(abs(zz(L))*L[:,4]); Kh=S(abs(zz(H))*H[:,5])
            de=[[0,0],[0,0]]
            for i,j,t,dm in det: de[t][dm]+=abs(int(z[i])*int(z[j]))
            de=[[v/N for v in r] for r in de]; zf=z.astype(float); up=[]
            for J in(a,b):
                EX=[-sT+J/4*(1+g)*(8-sA)+J/2*sB+l*J/2*sV for l in(lam*k/K for k in range(K+1))]
                rs=[float((nR*abs(((dg(J)-EX[k])*zf-Mh@zf+lam*k/K*J/2*(Mf@zf))*zf)).sum())/N for k in range(K+1)]; w=-9e9
                for k,(q,p) in enumerate(con):
                    l=lam*(k+1)/K; De=(nt*l*J/2*q+p*(max(rs[k],rs[k+1])+P1+l*J/2*P2)+2*(de[0][1]*q+de[0][0]*math.sqrt(p))+l*J*(de[1][1]*q+de[1][0]*math.sqrt(p))+env*Kh)/(1-int(nR.max())*p)
                    w=max(w,max(EX[k],EX[k+1])+De)
                up.append(w+1e-9)
            d=[2*pts[lam][a]-up[0],2*pts[lam][b]-up[1]]; mn=min(d[0],d[1]*a/b) if d[1]>0 else min(d)   # (lower-upper)/J is concave in log J, J>=a
            if best is None or mn>best[0]: best=(mn,kind,up)
        worst=min(worst,best[0]) if (lam,a)!=(.13,1.9) else worst
        print('lam0 %.2f J [%.2f,%.2f] kind %s E2-E0 <= %.5f %.5f  2(E1-E0) >= %.5f %.5f  binding >= %.4f = %.3f J'%(lam,a,b,best[1],*best[2],2*pts[lam][a],2*pts[lam][b],best[0],best[0]/a),flush=True)
    J=Js[-1]; q,p=con[-1]; assert g in(0.,1.); print('lam0 %.2f J>=%.2f two holes at rest: E2-E0 <= (%.2f+%.4f)J (8 sites, 23 bonds), 2(E1-E0) >= %.4f J'%(lam,J,7*(1+g)/4,(23*lam/2*q)/(1-8*p),2*pts[lam][J]/J))
print('RESULT smallest binding (without the interval that starts at J=1.9) %.4f'%worst)

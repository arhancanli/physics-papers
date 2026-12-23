"""Program B (written separately from program A): exact rational arithmetic. Denominators are cleared: T*W^m is a polynomial in U = u/s and Q = |grad u|^2/s^2 >= 0.
Positivity by Bernstein coefficients (integers; every average is rounded down, so they stay lower bounds) and bisection.
usage: program_b.py certificates planar|layers [KAPPA ...]
       program_b.py cells                   energies and space groups of the crystals, comparison at the corners, covering of the regions
"""
import sys,os,json,time
from fractions import Fraction as Q_
from math import comb
import numpy as np
def add(a,b,s=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+s*v
    return r
def mul(a,b):
    r={}
    for (i,j),v in a.items():
        for (k,l),w in b.items(): r[i+k,j+l]=r.get((i+k,j+l),0)+v*w
    return r
def sc(a,c): return {k:v*c for k,v in a.items()}
def bern(p,x0,x1,y0,y1):      # Bernstein coefficients on a rectangle, scaled to integers (common positive factor), as object array
    n=max(k[0] for k in p); m=max(k[1] for k in p); C=[[Q_(0)]*(m+1) for _ in range(n+1)]
    for (i,j),v in p.items(): C[i][j]+=v
    def line(c,a,b):
        d=len(c)-1; w=b-a; s=[sum(c[r]*comb(r,k)*a**(r-k) for r in range(k,d+1))*w**k for k in range(d+1)]
        return [sum(Q_(comb(k,r),comb(d,r))*s[r] for r in range(k+1)) for k in range(d+1)]
    C=[line(r,y0,y1) for r in C]; C=list(map(list,zip(*[line([C[i][j] for i in range(n+1)],x0,x1) for j in range(m+1)])))
    big=max(abs(v) for r in C for v in r); return np.array([[(v.numerator*(1<<500))//(v.denominator*(int(big)+1)) for v in r] for r in C],dtype=object)
def halve(B):                 # split along axis 0
    d=B.shape[0]-1; cur=B; L=[cur[0]]; R=[cur[d]]
    for r in range(d): cur=(cur[:-1]+cur[1:])>>1; L.append(cur[0]); R.append(cur[-1])
    return np.array(L,dtype=object),np.array(R[::-1],dtype=object)
def positive(p,box,name,limit=60000):
    st=[(bern(p,*box),0,0)]; cnt=0
    while st:
        B,dx,dy=st.pop(); cnt+=1
        if min(B[0,0],B[0,-1],B[-1,0],B[-1,-1])<=0: return False,name+' corner<=0'
        if B.min()>0: continue
        if cnt>limit: return False,name+' limit'
        # split the direction with the larger total variation of the coefficients
        vx=abs(B[1:]-B[:-1]).max(); vy=abs(B[:,1:]-B[:,:-1]).max() if B.shape[1]>1 else -1
        if vx>=vy: a,b=halve(B); st+=[(a,dx+1,dy),(b,dx+1,dy)]
        else: a,b=halve(B.T); st+=[(a.T,dx,dy+1),(b.T,dx,dy+1)]
    return True,'%s %d'%(name,cnt)
def check(C):
    kap,t,c,mu,ep,s=(Q_(C[x]) for x in ('kappa','t','c','mu','eps','s')); k=C['k']; e=ep*s*s; W={(0,0):Q_(1),(2,0):e,(0,1):e}; bs=[tuple(b) for b in C['basis']]
    def ser(co):     # numerators over W^(k+1) of F, Q F_Q, Q F_U
        F={};G={};H={}
        for (i,j),a in zip(bs,map(Q_,co)):
            F=add(F,mul({(i,j):a},W)); G=add(G,add(mul({(i,j):a*j},W),{(i,j+1):a*k*e},-1))
            if i: H=add(H,mul({(i-1,j+1):a*i},W))
            H=add(H,{(i+1,j+1):-2*k*e*a})
        return F,G,H
    Wk={(0,0):Q_(1)}
    for _ in range(k+1): Wk=mul(Wk,W)
    f,g,h=ser(C['a']); u=lambda n,v: {(n,0):v*s**n}
    base={(0,0):-c,(1,0):mu*s,(2,0):(kap+t)/2*s*s,(3,0):-s**3/6,(4,0):s**4/24}; R=add(mul(base,Wk),sc(h,s)); twod=bool(C['b']); out=[]; ok=True; r2=1/e
    root=lambda x: Q_(int((x*10**12).__ceil__()**0.5)+2,10**6)
    r=root(r2); assert r*r>=r2; S=lambda co,w: sum(abs(Q_(a))*w(i,j)*r**(i+2*j) for (i,j),a in zip(bs,co))
    if twod:
        f2,g2,h2=ser(C['b']); sg=add(add(sc(Wk,Q_(C['s0'])),f2),g2); hh=sc(h2,s/2); P1=add(sc(Wk,kap),sg); P2=sc(sg,-1); x=add(add(add(mul(u(1,kap),Wk),f),g),hh); y=add(g,hh,-1)
        T=add(add(mul(sc(mul(P1,P2),2),R),mul(P2,mul(x,x)),-1),mul(P1,mul(y,y)),-1)
        # lower bounds p1,p2 of P1,P2 (rational functions) over the half plane, by samples and then proof in three charts
        val=lambda p,U,V: sum(float(v)*U**i*V**j for (i,j),v in p.items()); sm=[val(sg,U,V)/val(Wk,U,V) for U in np.concatenate([np.linspace(-6,6,61),np.geomspace(6,400,25),-np.geomspace(6,400,25)]) for V in np.concatenate([np.linspace(0,9,37),np.geomspace(9,1e5,25)])]
        p1=Q_(int((float(kap)+min(sm))*500000),10**6); p2=Q_(int(-max(sm)*500000),10**6)
        if p1<=0 or p2<=0: return False,'sigma'
        for nm,p in (('P1',add(P1,sc(Wk,p1),-1)),('P2',add(P2,sc(Wk,p2),-1))):
            N=2*(k+1)            # weighted degree of W^(k+1) in (U,sqrt Q)
            c1=p; c2={(N-i-2*j,j):v for (i,j),v in p.items()}; c3={(i,N-i-2*j):v for (i,j),v in p.items()}     # U=1/V,Q=M/V^2 (V>0; V<0 by sign); U=m/Z,Q=1/Z^2
            assert min(a for a,_ in c2)>=0 and min(b for _,b in c3)>=0
            c2m={(a,b):v*(-1)**(N-a-2*b) for (a,b),v in c2.items()}      # V -> for U<0 use |V|
            for tag,q,bx in (('a',c1,(Q_(-3),Q_(3),Q_(0),Q_(9))),('b+',c2,(Q_(0),Q_(1,3),Q_(0),Q_(1))),('b-',c2m,(Q_(0),Q_(1,3),Q_(0),Q_(1))),('c',c3,(Q_(-1),Q_(1),Q_(0),Q_(1,3)))): o,m=positive(q,bx,nm+tag); ok&=o; out.append(m)
        psu=S(C['b'],lambda i,j:(i+2*k)*r)*s/2; X=S(C['a'],lambda i,j:1+j+k)+psu; Y=S(C['a'],lambda i,j:j+k)+psu
    else:
        x=add(add(mul(u(1,kap),Wk),f),sc(g,2)); T=add(mul(sc(R,2*kap),Wk),mul(x,x),-1); p1=kap;p2=Q_(1);Y=Q_(0);X=S(C['a'],lambda i,j:1+2*j+2*k)
    B1=S(C['a'],lambda i,j:(i+2*k)*r)*s; U0=3
    def far(z): # value and derivatives at |u|=z of z^4/24-z^3/6+A z^2-Bz-D ; all >0 implies >0 beyond
        A=(kap+t)/2-kap*kap/(2*p1); B=abs(mu)+kap*X/p1; Dd=c+B1+X*X/(2*p1)+Y*Y/(2*p2)
        return z**4/24-z**3/6+A*z*z-B*z-Dd>0 and z**3/6-z*z/2+2*A*z-B>0 and z*z/2-z+2*A>0 and z>1
    while not far(U0*s): U0+=1
    T={k_:v for k_,v in T.items() if v!=0}; dq=max(j for _,j in T); Tz={(i,dq-j):v for (i,j),v in T.items()}; cuts=sorted({-U0,-3,-1,0,1,2,4,U0} if U0>4 else {-U0,-1,0,1,2,U0})
    for a,b in zip(cuts[:-1],cuts[1:]):
        for nm,q,ys in (('T',T,((0,1),(1,4),(4,16))),('Tz',Tz,((0,Q_(1,16)),))):
            for y0,y1 in ys: o,m=positive(q,(Q_(a),Q_(b),Q_(y0),Q_(y1)),nm); ok&=o; out.append(m)
            if not ok: return ok,'; '.join(out)
    tot=sum(int(m.split()[1]) for m in out if m.split()[1].isdigit()); return ok,'u0=%.1f boxes %d'%(float(U0*s),tot)

# ---- crystals: exact third and fourth moments from the values on an N^3 grid modulo primes p = 1 mod N (Chinese remainders; N > 4*|h|_max, so the grid mean is the mean value),
#      and the space group from its generators: x -> Rx + w, coefficient at h.R is the one at h times exp(2 pi i h.w)
I3=[[1,0,0],[0,1,0],[0,0,1]]; M3=[[-1,0,0],[0,-1,0],[0,0,-1]]; Z2=[[-1,0,0],[0,-1,0],[0,0,1]]; Y2=[[-1,0,0],[0,1,0],[0,0,-1]]; C3=[[0,0,1],[1,0,0],[0,1,0]]; D2=[[0,1,0],[1,0,0],[0,0,-1]]
H_,Q1,Q3=Q_(1,2),Q_(1,4),Q_(3,4)
GENERATORS={'Ia-3d':[(I3,(H_,H_,H_)),(Z2,(H_,0,H_)),(Y2,(0,H_,H_)),(C3,(0,0,0)),(D2,(Q3,Q1,Q1)),(M3,(0,0,0))],
            'Im-3m':[(I3,(H_,H_,H_)),(Z2,(0,0,0)),(Y2,(0,0,0)),(C3,(0,0,0)),(D2,(0,0,0)),(M3,(0,0,0))]}
def symmetric(T):
    c={tuple(h):int(v) for h,v in T['coef']}
    for R,w in GENERATORS[T['group']]:
        for h,v in c.items():
            ph=sum(a*b for a,b in zip(h,w))%1; k=tuple(sum(h[i]*R[i][j] for i in range(3)) for j in range(3))
            if ph not in (0,H_) or c.get(k,0)!=(v if ph==0 else -v): return False
    return True
def energy(T):
    c={tuple(h):int(v) for h,v in T['coef']}; D=int(T['den']); g=Q_(T['g']); H=max(abs(x) for h in c for x in h); N=4*H+4; S=sum(abs(v) for v in c.values()); M=1; r3=r4=0; p=(2**30//N)*N+1
    assert all(c.get(tuple(-x for x in h))==v for h,v in c.items()) and (0,0,0) not in c
    while M<4*S**4:
        p-=N
        if any(p%q==0 for q in range(2,int(p**.5)+1)): continue
        z=next(z for z in (pow(a,(p-1)//N,p) for a in range(2,200)) if all(pow(z,N//q,p)!=1 for q in range(2,N+1) if N%q==0))
        F=np.array([[pow(z,(i*h)%N,p) for i in range(N)] for h in range(-H,H+1)],dtype=np.int64); A=np.zeros((2*H+1,)*3,dtype=np.int64)
        for h,v in c.items(): A[h[0]+H,h[1]+H,h[2]+H]=v%p
        for ax in range(3):
            A=np.moveaxis(A,ax,0); B=np.zeros((N,)+A.shape[1:],dtype=np.int64)
            for r in range(2*H+1): B=(B+F[r].reshape(N,1,1)*A[r][None]%p)%p
            A=np.moveaxis(B,0,ax)
        q=A*A%p; inv=pow(N**3,-1,p); s3=int((q*A%p).sum())%p*inv%p; s4=int((q*q%p).sum())%p*inv%p; i=pow(M,-1,p); r3+=M*((s3-r3)*i%p); r4+=M*((s4-r4)*i%p); M*=p
    if r3>M//2: r3-=M
    n=lambda h: h[0]**2+h[1]**2+h[2]**2; return sum(Q_(v*v)*(g*n(h)-1)**2 for h,v in c.items())/(2*D*D),Q_(sum(v*v for v in c.values()),2*D*D),Q_(r3,6*D**3),Q_(r4,24*D**4)
def cover(cells,reg):      # every cell is the convex hull of points on two neighbouring lines kappa = const, and on both lines the intervals of the cells follow each other in the same order from the lower to the upper boundary
    lo,up=({Q_(k):Q_(t) for k,t in reg[n]} for n in ('lower','upper')); ks=sorted(lo); strips=list(zip(ks,ks[1:]))+([(ks[-1],None)] if reg['all_larger_kappa'] else []); ok=sorted(up)==ks; used=0
    for a,b in strips:
        S=[]
        for z in cells:
            P=[(Q_(k),Q_(t)) for k,t in z['corners']]; K={k for k,_ in P}
            if z['all_larger_kappa']!=(b is None) or K!=({a} if b is None else {a,b}): continue
            S.append([(min(t for k,t in P if k==q),max(t for k,t in P if k==q)) for q in sorted(K)])
        S.sort(); used+=len(S)
        for n,q in enumerate([a] if b is None else [a,b]):
            pos=lo[q]
            for s in S: ok&=s[n][0]==pos; pos=s[n][1]
            ok&=pos==up[q]
    return ok and used==len(cells)
if __name__=='__main__':
    here=os.path.dirname(os.path.abspath(__file__)); load=lambda n: json.load(open(os.path.join(here,n+'.json'))); cert=load('certificates'); al=True
    if sys.argv[1]=='certificates':
        fam,ks=sys.argv[2],sys.argv[3:]; n=0
        for c in cert[fam]:
            if ks and c['kappa'] not in ks: continue
            t0=time.time(); o,m=check(c); al&=o; n+=1; print('corner kappa',c['kappa'],'t',c['t'],'c',c['c'],'PROVED' if o else 'NOT PROVED','|',m,flush=True); print('  %.0f s'%(time.time()-t0),file=sys.stderr)
        print('RESULT program B certificates',fam,*ks,'%d corners'%n,'OK' if al and n else 'FAIL')
    else:
        X,cells,reg=load('crystals'),load('cells'),load('region')
        for z in cells:
            T=X[z['crystal']]; e1,e2,s3,s4=energy(T); sy=symmetric(T); ok=sy and not (z['all_larger_kappa'] and e1!=0); gap=None
            for v in cert['planar' if z['theorem']=='A' else 'layers']:
                if [v['kappa'],v['t']] in z['corners']: d=Q_(v['c'])-Q_(v['kappa'])*e1-Q_(v['t'])*e2+s3-s4; gap=d if gap is None else min(gap,d); ok&=d>0
            al&=ok; print('crystal',z['crystal'],'E1',e1,'E2',e2,'S3',s3,'S4',s4); print('  group',T['group'],sy,'smallest c - e = %.3e'%float(gap),'OK' if ok else 'FAIL')
        for th in ('A','C'): o=cover([z for z in cells if z['theorem']==th],reg[th]); al&=o; print('region of Theorem',th,'covered',o)
        print('RESULT program B cells','OK' if al else 'FAIL')

# The mediator gadgets of Section 8 (Lemmas 8.1 to 8.3 and balanced links): explicit matrices, formal perturbation series. Wrong variants are marked "control".
import numpy as np, itertools, sys
from fractions import Fraction as Fr
from math import factorial, comb
rng=np.random.default_rng(5)
I=np.eye(2,dtype=int); X=np.array([[0,1],[1,0]]); Z=np.array([[1,0],[0,-1]]); iY=X@Z*-1  # iY=[[0,1],[-1,0]]
def kron(*a):
    r=np.array([[1]])
    for b in a: r=np.kron(r,b)
    return r
def string(s,n):            # s: dict site->'X','Z','Y'; Y's must be even in number: real matrix
    ny=sum(v=='Y' for v in s.values()); assert ny%2==0
    m=kron(*[{'X':X,'Z':Z,'Y':iY}.get(s.get(i),I) for i in range(n)])
    return m*(-1)**(ny//2)  # (iY)^{2r}=(-1)^r Y^{2r}
def ok(name,c): print(('PASS ' if c else 'FAIL ')+name); return c
allok=True
# ---- formal series.  terms: list of (weight, anc or None, matrix) ; K=sum of (1-Z_a)/2 (energy 1 per flipped ancilla)
def series(terms,dim,order,exact=False):
    conv=(lambda m: np.array([[Fr(int(v)) if float(v).is_integer() else Fr(v) for v in r] for r in m],dtype=object)) if exact else (lambda m:np.array(m,float))
    T=[(w,(0 if a is None else 1<<a),conv(m)) for w,a,m in terms]
    one=conv(np.eye(dim,dtype=int)); Om=[{0:one}]; h=[None]
    for n in range(1,order+1):
        new={}
        for w,a,m in T:
            if w<=n:
                for c,o in Om[n-w].items():
                    k=c^a; new[k]=new.get(k,0*one)+m.dot(o)
        hn=new.pop(0,0*one)
        for l in range(1,n):
            for c,o in Om[l].items():
                if c: new[c]=new.get(c,0*one)-o.dot(h[n-l])
        h.append(hn); Om.append({c:(-o/Fr(bin(c).count('1')) if exact else -o/bin(c).count('1')) for c,o in new.items() if np.any(o!=0)})
    return h[1:]
def scal(m): m=np.array(m,float); return np.abs(m-m[0,0]*np.eye(len(m))).max()
# ---- G1 link formula for two singlet tetrahedra
sp=[np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.array([[1,0],[0,-1]])/2]
S=[[kron(*[sp[a] if i==j else I for i in range(4)]) for a in range(3)] for j in range(4)]
K=sum(S[i][a]@S[j][a] for i in range(4) for j in range(i) for a in range(3)).real+1.5*np.eye(16)
e=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
s12=sum(S[0][a]@S[1][a] for a in range(3)).real; s13=sum(S[0][a]@S[2][a] for a in range(3)).real
w,v=np.linalg.eigh(K); B=v[:,:2]                         # singlets
w2,v2=np.linalg.eigh(B.T@s12@B); B=B@v2[:,::-1]           # Z=+1 first (S1.S2=+1/4)
if (B.T@s13@B)[0,1]<0: B[:,1]*=-1
u=np.array([[0,1],[np.sqrt(3)/2,-.5],[-np.sqrt(3)/2,-.5]])  # (X,Z) components
sig=[X,Z]; A=[np.eye(2)+u[p,0]*X+u[p,1]*Z for p in range(3)]
def h2(J):
    T=sum(J[i,j]*np.kron(S[i][a],S[j][a]) for i in range(4) for j in range(4) for a in range(3)).real
    KK=np.kron(K,np.eye(16))+np.kron(np.eye(16),K); BB=np.kron(B,B); TB=T@BB
    r1=np.abs(BB.T@TB).max(); r2=np.abs(KK@TB-2*TB).max()
    return -TB.T@TB/2,r1,r2
def formula(J,U=None):
    Jh=e[1:]@J@e[1:].T; AA=A if U is None else U
    return -sum(Jh[p,q]**2*np.kron(AA[p],AA[q]) for p in range(3) for q in range(3))/6
err=0;bad=9
for t in range(6):
    J=rng.normal(size=(4,4)); h,r1,r2=h2(J); err=max(err,r1,r2,np.abs(h-formula(J)).max())
    bad=min(bad,np.abs(h-formula(J,[A[1],A[0],A[2]])).max())
allok&=ok('G1 h=-(1/6)sum Jhat_pq^2 (1+u_p.s)(1+u_q.s\'), PTP=0, energy 2: err %.1e; control (u_1,u_2 exchanged) err %.2f refused'%(err,bad),err<1e-12 and bad>1e-2)
def links(M):        # J>=0 with two-body part exactly M (2x2, order X,Z)
    c=-6*np.array([[(4/9)*u[p]@M@u[q] for q in range(3)] for p in range(3)]); c-=c.min()
    J=e[1:].T@np.sqrt(c)@e[1:]; return J-J.min()
err=0; bad=9
for t in range(20):
    M=rng.normal(size=(2,2)); J=links(M); h,_,_=h2(J); T=sum(M[a,b]*np.kron(sig[a],sig[b]) for a in range(2) for b in range(2))
    err=max(err,scal(h-T),-J.min()); J[0,0]+=.5; bad=min(bad,scal(h2(J)[0]-T))
allok&=ok('G1b every real 2x2 M: antiferromagnetic balanced link gives constant + sum M_ab s_a s\'_b exactly, no field: err %.1e; control (one bond changed) %.2f refused'%(err,bad),err<1e-12 and bad>1e-2)
# ---- G2 crossed mediators for YY
n=2; xi,xj,zi,zj=[string(d,2) for d in ({0:'X'},{1:'X'},{0:'Z'},{1:'Z'})]; xx=xi@xj; zz=zi@zj; yy=string({0:'Y',1:'Y'},2)
def coeffs(m): return [Fr(0)+sum(m[i,k]*int(p[k,i]) for i in range(4) for k in range(4))/4 for p in (np.eye(4,dtype=int),xx,yy,zz)]
h=series([(1,0,xi+xj),(1,1,zi+zj),(2,None,2*xx+2*zz)],4,4,True)
c=coeffs(h[3]); res=h[3]-sum(q*p for q,p in zip(c,(np.eye(4,dtype=int),xx,yy,zz)))
print('   order1',coeffs(h[0]),'order2',list(map(str,coeffs(h[1]))),'order3',scal(h[2]),'order4 (1,XX,YY,ZZ)=',list(map(str,c)),'rest',np.abs(res.astype(float)).max())
allok&=ok('G2 orders 1-3 scalar, order 4 has YY',max(map(scal,h[:3]))==0 and c[2]!=0 and np.abs(res.astype(float)).max()==0)
hm=series([(1,0,xi-xj),(1,1,zi+zj),(2,None,-2*xx+2*zz)],4,4,True); cm=coeffs(hm[3]); print('   sign flipped letter:',list(map(str,cm)))
allok&=ok('G2 sign of YY can be chosen',cm[2]==-c[2])
M4=xi+xj+zi+zj; hb=series([(1,0,M4),(2,None,M4@M4)],4,4,True); allok&=ok('G2 control: one mediator for all four letters, order 2 cancelled, gives no YY (coefficient %s)'%coeffs(hb[3])[2],scal(hb[1])==0 and coeffs(hb[3])[2]==0)
hb=series([(1,0,xi+xj),(1,1,zi+zj)],4,4,True); allok&=ok('G2 control: without V_2 order 2 is not scalar (%.1f)'%scal(hb[1]),scal(hb[1])>0)
# ---- G3 sign-averaged mediators for strings without Y
def E0(l,sgn): return [t+(1,) for t in itertools.product((1,-1),repeat=l-1) if np.prod(t)==sgn]
def gadget(strings,n,drop=0):
    terms=[];a=0
    for letters,weights,sgn in strings:
        l=len(letters); els=E0(l,sgn)
        for ep in els[drop:] if drop else els:
            byw={}
            for ei,(s,P),wt in zip(ep,letters,weights): byw.setdefault(wt,[]).append(ei*(string({s:P},n) if P!='1' else np.eye(2**n,dtype=int)))
            terms+=[(wt,a,sum(m)) for wt,m in byw.items()]; a+=1
        
    return terms,a
cat=lambda r: comb(2*r,r)//(r+1)
def cl(l,sgn): return sgn*(-1)**(l//2)*cat(l//2-1)*factorial(l)*2**(l-2)
def prod(letters,n):
    m=np.eye(2**n,dtype=int)
    for s,P in letters: m=m@(string({s:P},n) if P!='1' else np.eye(2**n,dtype=int))
    return m
tests=[('three overlapping non-commuting strings, 4 letters',3,4,[([(0,'X'),(1,'X'),(2,'X'),(0,'1')],[1]*4,1),([(0,'Z'),(1,'Z'),(2,'X'),(0,'1')],[1]*4,-1),([(0,'Z'),(1,'X'),(2,'Z'),(0,'1')],[1]*4,1)]),
 ('mixed lengths with weights, order 6',4,6,[([(0,'X'),(1,'Z'),(2,'X'),(3,'X'),(0,'1'),(1,'1')],[1]*6,1),([(0,'Z'),(1,'X'),(3,'Z'),(0,'1')],[1,2,2,1],-1)])]
for name,n,m,st in tests:
    T,na=gadget(st,n); h=series(T,2**n,m); low=max(map(scal,h[:-1])); tgt=sum(cl(len(l),s)*prod(l,n) for l,_,s in st)
    d=h[-1]-tgt; err=scal(d); allok&=ok('G3 %s: %d mediators, orders<%d scalar (%.1e), order %d = scalar + predicted (err %.1e of %.0f)'%(name,na,m,low,m,err,np.abs(tgt).max()),low<1e-9 and err<1e-7)
    T,na=gadget(st,n,1); h=series(T,2**n,m); low=max(map(scal,h[:-1])); allok&=ok('G3 control: one mediator per string missing: lower orders not scalar (%.1f)'%low,low>.5)
# ---- G4 removal of Y pairs: V_1 = X_a (P + eps Q), P=X^{2r}, Q=Z^{2r} A
for r,n in ((1,3),(2,5)):
    P=string({i:'X' for i in range(2*r)},n); Q=string({**{i:'Z' for i in range(2*r)},2*r:'X'},n); Y=string({**{i:'Y' for i in range(2*r)},2*r:'X'},n)
    for eps in (1,-1):
        h=series([(1,0,P+eps*Q)],2**n,2); allok&=ok('G4 r=%d eps=%+d: order 2 = -2 -2 eps (-1)^r Y^{2r}A'%(r,eps),np.abs(h[1]+2*np.eye(2**n)+2*eps*(-1)**r*Y).max()<1e-12 and scal(h[0])==0)
    h=series([(1,0,P+Q)],2**n,2); allok&=ok('G4 control: wrong sign rule refused',np.abs(h[1]+2*np.eye(2**n)-2*(-1)**r*Y).max()>1)
print('RESULT','ALL PASS' if allok else 'FAILURE')

# Plaquettes of four sites 0=(0,0), 1=(1,0), 2=(1,1), 3=(0,1). Floating point; looks for mistakes, proves nothing.
# Checks Proposition 6. Orbitals: c=(s0-s2)/sqrt2, d=(s1-s3)/sqrt2, a=(s0+s2)/sqrt2, b=(s1+s3)/sqrt2, G=(a+b)/sqrt2, M=(a-b)/sqrt2.
import numpy as np, sys, resource
from scipy.linalg import expm
import scipy.sparse as sp, scipy.sparse.linalg as sl
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def modes(m):
    a=np.array([[0,1.],[0,0]]); z=np.diag([1.,-1]); I=np.eye(2); out=[]
    for k in range(m):
        x=np.eye(1)
        for j in range(m): x=np.kron(x,z if j<k else a if j==k else I)
        out.append(x)
    return out
T_=lambda x:x.conj().T; r2=2**.5; er=lambda A,B:abs(A-B).max()
pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
spin=lambda u,v:[.5*sum(p[i,j]*(T_(u[i])@v[j]) for i in (0,1) for j in (0,1) if p[i,j]!=0) for p in pauli]
num=lambda u:sum(T_(x)@x for x in u)
pairc=lambda u,v:T_(u[0])@T_(v[1])-T_(u[1])@T_(v[0])      # creates a singlet pair on u, v
lin=lambda co,us:[sum(k*u[q] for k,u in zip(co,us)) for q in (0,1)]
# ---- A. 256 x 256: true site operators
f=modes(8); s=[[f[2*i],f[2*i+1]] for i in range(4)]
c,d,a,b=lin([1/r2,-1/r2],[s[0],s[2]]),lin([1/r2,-1/r2],[s[1],s[3]]),lin([1/r2,1/r2],[s[0],s[2]]),lin([1/r2,1/r2],[s[1],s[3]])
G,M=lin([1/r2,1/r2],[a,b]),lin([1/r2,-1/r2],[a,b]); eps=[1,-1,1,-1]
hop=-sum(T_(s[i][q])@s[(i+1)%4][q]+T_(s[(i+1)%4][q])@s[i][q] for i in range(4) for q in (0,1))
check("hopping on the four sides = -2 n_G + 2 n_M = -2 (a*b + b*a), nothing for c and d",max(er(hop,-2*num(G)+2*num(M)),er(hop,-2*sum(T_(a[q])@b[q]+T_(b[q])@a[q] for q in (0,1))))<1e-12)
st=[sum(eps[i]*spin(s[i],s[i])[k] for i in range(4)) for k in range(3)]
n=[spin(c,c)[k]-spin(d,d)[k] for k in range(3)]; R=[spin(a,a)[k]-spin(b,b)[k] for k in range(3)]
check("staggered spin of the four sites = (S^c-S^d) + (S^a-S^b), second part = (G*sM + M*sG)/2",max(max(er(st[k],n[k]+R[k]),er(R[k],spin(G,M)[k]+spin(M,G)[k])) for k in range(3))<1e-12)
half=[.5*st[k]-.5*(spin(s[0],s[2])[k]+spin(s[2],s[0])[k]-spin(s[1],s[3])[k]-spin(s[3],s[1])[k]) for k in range(3)]
check("S^c-S^d = half the staggered spin minus hops along the diagonals that act on the spin",max(er(n[k],half[k]) for k in range(3))<1e-12)
Ds=pairc(c,d); bd=lambda i,j:pairc(s[i],s[j]); dw=bd(0,1)+bd(3,2)-bd(0,3)-bd(1,2); es=bd(0,1)+bd(3,2)+bd(0,3)+bd(1,2)
check("sum of the four bond pairs with the signs of d-wave = 2 D*",er(dw,2*Ds)<1e-12)
check("sum with equal signs = 2 G*G* - 2 M*M*, no c and d at all",er(es,2*T_(G[0])@T_(G[1])-2*T_(M[0])@T_(M[1]))<1e-12)
check("control: opposite sign, or equal signs, is not 2 D*",er(dw,-2*Ds)>.5 and er(es,2*Ds)>.5)
def lab(p): # the same operators after the sites are renamed i -> p[i]
    t=[s[p[i]] for i in range(4)]; sg=sum(eps[i]*spin(t[i],t[i])[2] for i in range(4)); B=lambda i,j:pairc(t[i],t[j]); return sg,B(0,1)+B(3,2)-B(0,3)-B(1,2)
res=[(nm,lab(p),x,y) for nm,p,x,y in (("quarter turn",(1,2,3,0),-1,-1),("bond mirror",(1,0,3,2),-1,1),("diagonal mirror",(0,3,2,1),1,-1))]
check("quarter turn: both change sign; bond mirror: only the staggered spin; diagonal mirror: only the pair",all(er(u[0],x*st[2])<1e-12 and er(u[1],y*dw)<1e-12 for _,u,x,y in res))
# partial average over a, b with the thermal weight of the hopping (any t/T) : E(S_i)=S^(c or d)/2, E(bond pair)=+-D*/2, E(n_i)=(N^(c or d)+1)/2
for th in (.3,2.,30.):
    w=expm(-th*hop); w/=np.trace(w)/16          # trace over 256 states = 16 x trace over a, b
    def words(x=np.eye(256),k=0):      # a complete set of operators of c and d, one after the other
        if k==4: yield x; return
        g=(c[0],c[1],d[0],d[1])[k]
        for y in (None,g,T_(g),T_(g)@g): yield from words(x if y is None else x@y,k+1)
    def same(A,B): D_=(A-B)@w; return max(abs((D_*x.T).sum()) for x in words())/256
    e=[same(s_op,t_op) for s_op,t_op in [(spin(s[i],s[i])[2],.5*spin([c,d][i%2],[c,d][i%2])[2]) for i in range(4)]+[(bd(0,1),.5*Ds),(bd(3,2),.5*Ds),(bd(0,3),-.5*Ds),(bd(1,2),-.5*Ds)]+[(num(s[i]),.5*num([c,d][i%2])+.5*np.eye(256)) for i in range(4)]]
    check("average over a, b at t/T = %.1f: S_i -> S^(c,d)/2, bond pair -> + or - D*/2, n_i -> (N^(c,d)+1)/2"%th,max(e)<1e-10,"error %.0e"%max(e))
del f,s,c,d,a,b,G,M,hop,st,n,R,half,Ds,dw,es
# ---- two plaquettes, 65536 states, true site operators, T = 0: the correlations of Proposition 6
def smodes(m):
    a=sp.csr_matrix([[0,1.],[0,0]]); z=sp.diags([1.,-1.]); out=[]
    for k in range(m):
        x=sp.identity(1,format="csr")
        for j in range(m): x=sp.kron(x,z if j<k else a if j==k else sp.identity(2),format="csr")
        out.append(x)
    return out
f=smodes(16); t,Vs,Vc=.7,1.,.6; P=[]
for x in (0,1):
    s=[[f[8*x+2*i],f[8*x+2*i+1]] for i in range(4)]; c,d=lin([1/r2,-1/r2],[s[0],s[2]]),lin([1/r2,-1/r2],[s[1],s[3]])
    zz=lambda u,v:.5*(T_(u[0])@v[0]-T_(u[1])@v[1]); pm=lambda u:T_(u[0])@u[1]
    P.append(dict(hop=-t*sum(T_(s[i][q])@s[(i+1)%4][q]+T_(s[(i+1)%4][q])@s[i][q] for i in range(4) for q in (0,1)),nz=zz(c,c)-zz(d,d),np=pm(c)-pm(d),D=pairc(c,d),S=[zz(s[i],s[i]) for i in range(4)],So=[zz(c,c),zz(d,d)],b=[pairc(s[0],s[1]),pairc(s[1],s[2]),pairc(s[3],s[2]),pairc(s[0],s[3])],den=[num(s[i]) for i in range(4)]))
del f; X,Y=P; H=X['hop']+Y['hop']-Vs*(X['nz']@Y['nz']+.5*(X['np']@T_(Y['np'])+T_(X['np'])@Y['np']))-.5*Vc*(X['D']@T_(Y['D'])+T_(X['D'])@Y['D'])
E,W=sl.eigsh(H,k=2,which='SA',ncv=12); w=W[:,0]; ev=lambda A,B:float((T_(A)@w)@(B@w)); DD=ev(X['D'],T_(Y['D'])); nn=ev(X['nz'],Y['nz'])
check("one ground state",E[1]-E[0]>1e-6,"gap %.3f, pair correlation %.4f, spin correlation %.4f"%(E[1]-E[0],DD,nn))
sgn=[1,-1,1,-1]; e1=max(abs(ev(X['b'][i],T_(Y['b'][j]))-sgn[i]*sgn[j]*DD/4) for i in range(4) for j in range(4)); e2=max(abs(ev(X['S'][i],Y['S'][j])-ev(X['So'][i%2],Y['So'][j%2])/4) for i in range(4) for j in range(4))
e3=abs(sum(eps[i]*eps[j]*ev(X['S'][i],Y['S'][j]) for i in range(4) for j in range(4))-nn); e4=abs(sum(ev(X['b'][i],T_(Y['b'][j])) for i in range(4) for j in range(4))); e5=max(abs(ev(x,x*0+sp.identity(65536))-1) for x in X['den'])
check("bond pairs: +<D*D>/4 for parallel, -<D*D>/4 for perpendicular bonds, sum with equal signs 0; site spins and densities",max(e1,e2,e3,e4,e5)<1e-7 and DD>.01,"error %.0e"%max(e1,e2,e3,e4,e5))
print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)

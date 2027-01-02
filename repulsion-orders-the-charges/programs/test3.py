# test3.py : tests of cert3.py: blocks against a brute-force fermion ring on the whole Fock space; cover of the region
import sys, numpy as np, importlib.util
from fractions import Fraction as Q
sp=importlib.util.spec_from_file_location("cert3","cert3.py"); T=importlib.util.module_from_spec(sp); sp.loader.exec_module(T)
def fermion(L,U,V,na,nd):        # fermion ring, sector (na,nd), closing sign (-1)^(N_s-1), hopping -1, signs counted from the occupation order
    by={k:[m for m in range(1<<L) if bin(m).count("1")==k] for k in (na,nd)}
    def hop(k):
        st=by[k]; ix={m:i for i,m in enumerate(st)}; M=np.zeros((len(st),)*2)
        for m in st:
            for j in range(L):
                a,b=j,(j+1)%L; cl=(-1)**(k-1) if b==0 else 1
                for x,y in ((a,b),(b,a)):   # c*_x c_y
                    if m>>y&1 and not m>>x&1:
                        s=(-1)**bin(m&((1<<y)-1)).count("1"); m2=m^(1<<y); s*=(-1)**bin(m2&((1<<x)-1)).count("1"); M[ix[m2|1<<x],ix[m]]-=cl*s
        return M
    A,B=hop(na),hop(nd); H=np.kron(A,np.eye(len(B)))+np.kron(np.eye(len(A)),B)
    d=[]
    for u in by[na]:
        for v in by[nd]:
            n=[(u>>j&1,v>>j&1) for j in range(L)]; q=[x+y-1 for x,y in n]
            d.append(U*sum((x-.5)*(y-.5) for x,y in n)+V*sum(q[j]*q[(j+1)%L] for j in range(L)))
    return H+np.diag(d)
for L in (2,4):
    for U,V in ((0.,4.),(3.,7.),(-5.,4.5),(4.,1.)):
        a=np.sort(np.concatenate([np.linalg.eigvalsh(fermion(L,U,V,x,y)) for x in range(L+1) for y in range(L+1)]))
        b=np.sort(np.concatenate([np.repeat(np.linalg.eigvalsh(T.mat(bl,U,V)),bl[0]) for bl in T.ring(L)]))+L*(U/4-V)
        print("L",L,"U,V",U,V,"levels",len(a),"largest difference %.1e"%abs(a-b).max()); assert abs(a-b).max()<1e-10
# odd rings have no fermion form here: spin operators by Kronecker products, L = 3
import functools
L=3; Sp=np.array([[0,1.],[0,0]]); Z=np.diag([1.,-1]); I2=np.eye(2); kr=lambda d:functools.reduce(np.kron,[d.get(k,I2) for k in range(2*L)])
for U,V in ((2.,5.),(-3.,4.)):
    H=sum(kr({i+L*s:Sp,(i+1)%L+L*s:Sp.T})+kr({i+L*s:Sp.T,(i+1)%L+L*s:Sp}) for i in range(L) for s in (0,1))
    q=[(kr({i:Z})+kr({i+L:Z}))/2 for i in range(L)]; H=H+U/4*sum(kr({i:Z,i+L:Z}) for i in range(L))+V*sum(q[i]@q[(i+1)%L] for i in range(L))
    b=np.sort(np.concatenate([np.repeat(np.linalg.eigvalsh(T.mat(bl,U,V)),bl[0]) for bl in T.ring(L)]))+L*(U/4-V)
    d=abs(np.linalg.eigvalsh(H)-b).max(); print("L 3 U,V",U,V,"largest difference %.1e"%d); assert d<1e-10
A=fermion(6,1.,5.,3,3); a=np.linalg.eigvalsh(A); b=np.sort(np.concatenate([np.linalg.eigvalsh(T.mat(bl,1.,5.)) for bl in T.ring(6) if len(bl[2]) and bl[4]])); print("L 6 sector 3,3: two lowest",a[:2],"ordered blocks",[round(float(np.linalg.eigvalsh(T.mat(bl,1.,5.))[0])+6*(.25-5),9) for bl in T.ring(6) if bl[4]])
# cover of the region {w >= 4, all U}: exact fractions of the printed decimals as doubles
def val(x): return None if "inf" in x else Q(float(x))
bx=[]
for l in open("boxes.txt"):
    if l.strip() and not l.startswith("#"):
        a,b,c,d,_=l.split("#")[0].split(); bx.append((a,b,c,d))
us=sorted({val(x) for r in bx for x in r[:2] if "inf" not in x}); ws=sorted({val(x) for r in bx for x in r[2:] if "inf" not in x}|{Q(4)})
um=[us[0]-1]+[(x+y)/2 for x,y in zip(us,us[1:])]+[us[-1]+1]; wm=[(x+y)/2 for x,y in zip(ws,ws[1:])]+[ws[-1]+1]
import bisect; cov=[[0]*len(wm) for _ in um]
for a,b,c,d in bx:
    i0=0 if a=="-inf" else bisect.bisect_right(um,val(a)); i1=len(um) if b=="inf" else bisect.bisect_left(um,val(b))
    j0=bisect.bisect_right(wm,val(c)); j1=len(wm) if d=="inf" else bisect.bisect_left(wm,val(d)); assert i1>i0 and j1>j0
    for i in range(i0,i1):
        for j in range(j0,j1): cov[i][j]+=1
h=sum(x==0 for r in cov for x in r); print("boxes",len(bx),"elementary cells",len(um)*len(wm),"uncovered",h,"covered twice",sum(x>1 for r in cov for x in r),"lowest w",min(ws)); assert h==0 and min(ws)==4; print("RESULT test3 OK")

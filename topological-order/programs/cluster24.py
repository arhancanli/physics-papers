# Clusters of tetrahedra with true spins 1/2. For each pseudospin product state p_j a Lanczos run gives Pi p_j and H Pi p_j (Pi = spectral
# projection on the low band), hence the canonical effective Hamiltonian G^-1/2 M G^-1/2, G=P Pi P, M=P H Pi P, which is expanded in ALL Pauli strings.
# usage: cluster24.py small   (two tetrahedra and one ring, wrong variants; seconds)      cluster24.py big   (24 spins; some minutes, 3 GB)
# Needs a C compiler (cc). The kernel is compiled into a temporary directory.
import numpy as np, itertools, ctypes, sys, time
from concurrent.futures import ThreadPoolExecutor
import tempfile, subprocess, os
KERNEL="""void heis(long N,const unsigned*st,const int*idx,int nb,const int*bi,const int*bj,const double*J,const double*v,double*w){
  for(long k=0;k<N;k++){unsigned s=st[k];double a=0,d=0;
    for(int b=0;b<nb;b++){ if(((s>>bi[b])^(s>>bj[b]))&1u){a+=0.5*J[b]*v[idx[s^((1u<<bi[b])|(1u<<bj[b]))]];d-=0.25*J[b];} else d+=0.25*J[b];}
    w[k]=a+d*v[k];}}"""
_d=tempfile.TemporaryDirectory(); _c=os.path.join(_d.name,"k.c"); open(_c,"w").write(KERNEL)
subprocess.run(["cc","-O2","-shared","-fPIC",_c,"-o",_c[:-1]+"so"],check=True); lib=ctypes.CDLL(_c[:-1]+"so")
def P_(a,t): return a.ctypes.data_as(ctypes.POINTER(t))
R3=np.sqrt(3)
def link(kind,t,u,g):
    # g = amplitude (lambda or lambda sqrt s); spin (t,i) -> site 4t+i-1
    S=lambda t,i:4*t+i-1
    if kind=="Z": L=[(1,1,2*R3),(2,2,2*R3)]
    elif kind=="X": L=[(1,1,4),(1,2,2),(2,1,2),(1,3,4),(3,1,4)]
    elif kind=="X_T0": L=[(1,3,2),(1,4,-2),(3,1,2),(4,1,-2)]
    elif kind=="X_no2": L=[(1,1,4),(1,3,4),(3,1,4)]
    elif kind=="X_BB": L=[(1,1,2)]+[(3,3,2),(4,4,2),(3,4,-2),(4,3,-2)]
    elif kind=="Z_1bond": L=[(1,1,2*R3*np.sqrt(2))]
    return [(S(t,i),S(u,j),g*c) for i,j,c in L]
def bonds(nt,links,lam,field=True,lam2=None):
    b=[]; f=np.zeros(nt)
    for kind,t,u,w in links:
        b+=link(kind,t,u,lam*np.sqrt(w)); f[t]+=w/2; f[u]+=w/2
    for t in range(nt):
        for i,j in itertools.combinations(range(4),2):
            J=1.0
            if (i,j)==(0,1) and field: J-=2*f[t]*lam**2
            b.append((4*t+i,4*t+j,J))
    return b,f
def pseudo():
    # singlets of 4 spins in the 16-dim space; Z=+1: S1.S2=+1/4 ; sign fixed by <+|S1.S3|-> = +sqrt3/4
    up=[np.array([[0,1],[0,0]],float)]; sz=np.diag([.5,-.5]); sp=up[0]; sm=sp.T
    def op(o,i): # bit i of the index = 1 means spin down
        M=np.array([[1.]]); 
        for k in range(4): M=np.kron(o if k==i else np.eye(2),M)
        return M
    dot=lambda i,j: op(sz,i)@op(sz,j)+.5*(op(sp,i)@op(sm,j)+op(sm,i)@op(sp,j))
    K=1.5*np.eye(16)+sum(dot(i,j) for i,j in itertools.combinations(range(4),2))
    w,v=np.linalg.eigh(K+1e-3*dot(0,1)); p,m=(v[:,1],v[:,0])
    assert abs(m@K@m)<1e-9 and abs(p@K@p)<1e-9 and abs(p@dot(0,1)@p-.25)<1e-12 and abs(m@dot(0,1)@m+.75)<1e-12
    if p@dot(0,2)@m<0: m=-m
    assert abs(p@dot(0,2)@m-R3/4)<1e-12
    return p,m
PP=pseudo()
class Space:
    def __init__(s,nt):
        n=4*nt; a=np.arange(1<<n,dtype=np.uint32); c=np.zeros(1<<n,np.int8)
        for k in range(n): c+=((a>>k)&1).astype(np.int8)
        s.st=a[c==n//2].copy(); s.idx=np.full(1<<n,-1,np.int32); s.idx[s.st]=np.arange(len(s.st),dtype=np.int32); s.N=len(s.st); s.nt=nt
        # P-basis: support = product of the six Sz=0 states of each tetrahedron
        six=[k for k in range(16) if bin(k).count("1")==2]
        idx=np.array([0]); 
        for t in range(nt): idx=(idx[:,None]+np.array(six)[None,:]*16**t).ravel()
        s.sup=s.idx[idx]; amp=np.array([PP[0][six],PP[1][six]])
        s.amp=amp; s.nsup=len(idx)
    def pvec(s,j): # bit t of j =1 -> Z_t=-1
        v=np.array([1.]); 
        for t in range(s.nt): v=(v[:,None]*s.amp[(j>>t)&1][None,:]).ravel()
        w=np.zeros(s.N); w[s.sup]=v; return w
    def overlaps(s,w): # <p_i|w> for all i
        a=w[s.sup].reshape((6,)*s.nt)          # axis t = tetrahedron t
        for t in range(s.nt): a=np.moveaxis(np.tensordot(s.amp,a,axes=(1,t)),0,t)
        return a.transpose(range(s.nt)[::-1]).ravel()  # index bit t
def heff(sp,b,m,threads=1):
    bi=np.array([x[0] for x in b],np.int32); bj=np.array([x[1] for x in b],np.int32); J=np.array([x[2] for x in b],float)
    shift=1.5*sp.nt; D=2**sp.nt; G=np.zeros((D,D)); M=np.zeros((D,D)); errs=np.zeros(D)
    def column(j):
        v=sp.pvec(j); V=[v]; al=[]; be=[]; O=[sp.overlaps(v)]
        for k in range(m):
            w=np.empty(sp.N); lib.heis(ctypes.c_long(sp.N),P_(sp.st,ctypes.c_uint),P_(sp.idx,ctypes.c_int),len(b),P_(bi,ctypes.c_int),P_(bj,ctypes.c_int),P_(J,ctypes.c_double),P_(V[-1],ctypes.c_double),P_(w,ctypes.c_double))
            w+=shift*V[-1]; al.append(V[-1]@w)
            for _ in range(2):
                for x in V: w-=(x@w)*x
            nb=np.linalg.norm(w)
            if nb<1e-13 or k==m-1: break
            be.append(nb); V.append(w/nb); O.append(sp.overlaps(V[-1]))
        O=np.array(O)
        for mm in (len(al)-1,len(al)):
            e,u=np.linalg.eigh(np.diag(al[:mm])+np.diag(be[:mm-1],1)+np.diag(be[:mm-1],-1)); lo=e<0.4
            g=(u[:,lo]*u[0,lo]).sum(1); h=(u[:,lo]*(e[lo]*u[0,lo])).sum(1)
            if mm==len(al)-1: g0,h0=g@O[:mm],h@O[:mm]
        G[:,j]=g@O[:mm]; M[:,j]=h@O[:mm]; errs[j]=max(abs(G[:,j]-g0).max(),abs(M[:,j]-h0).max())
    with ThreadPoolExecutor(threads) as ex: list(ex.map(column,range(D)))
    err=errs.max(); G=(G+G.T)/2; asym=abs(M-M.T).max(); M=(M+M.T)/2
    e,u=np.linalg.eigh(G); g=u@np.diag(e**-.5)@u.T
    return g@M@g,err,asym
PA={"I":np.eye(2),"X":np.array([[0,1],[1,0.]]),"Y":np.array([[0,-1j],[1j,0]]),"Z":np.diag([1.,-1])}
def paulis(H,n):
    a=H.reshape((2,)*(2*n)).astype(complex)   # row axes n-1..0, then column axes n-1..0
    out={}
    T=np.array([PA[c].T/2 for c in "IXYZ"])      # tr(P H)/2 = sum P_ji H_ij
    for t in range(n):                         # contract tetrahedron n-1-t each time: row axis 0, column axis (n-t)
        a=np.tensordot(a,T,axes=((0,n-t),(1,2)))
    # axes now: pauli index of tetrahedra n-1..0
    for ix in itertools.product(range(4),repeat=n): out["".join("IXYZ"[k] for k in ix[::-1])]=a[ix].real
    return out
def extrap(lams,vals): # polynomial through all points, value and slope at 0
    c=np.linalg.solve(np.vander(lams,increasing=True),vals); return c
def expect(nt,links,f):
    E={}
    def add(d,c): 
        k="".join(d.get(t,"I") for t in range(nt)); E[k]=E.get(k,0)+c
    for kind,t,u,w in links:
        q=kind[0]; add({t:q,u:q},-w); add({},-w*(2.5 if q=="Z" else 2)); add({t:"Z"},w/2); add({u:"Z"},w/2)
    for t in range(nt): add({},f[t]/2); add({t:"Z"},-f[t])
    return E
def run(name,nt,links,lams,m,field=True,sp=None,top=6):
    sp=sp or Space(nt); C=[]; t0=time.time()
    for l in lams:
        b,f=bonds(nt,links,l,field); H,err,asym=heff(sp,b,m,4 if nt>4 else 1); C.append(paulis(H,nt))
        Jmin=min(x[2] for x in b)
    E=expect(nt,links,f if field else 0*f); keys=list(C[0]); A=np.array([[c[k] for k in keys] for c in C])/np.array(lams)[:,None]**2
    x=extrap(np.array(lams),A); z=dict(zip(keys,x[0])); s=dict(zip(keys,x[1] if len(lams)>1 else 0*x[0]))
    bad=sorted(keys,key=lambda k:-abs(z[k]-E.get(k,0)))[:top]
    print(f"== {name}: {nt} tetrahedra, dim {sp.N}, {len(b)} bonds, smallest J {Jmin:.4f}, Lanczos change {err:.1e}, asym {asym:.1e}, {time.time()-t0:.0f}s")
    big=[k for k in keys if abs(E.get(k,0))>1e-12]
    print("   expected nonzero strings, extrapolated lambda->0 (expected):"," ".join(f"{k}:{z[k]:.5f}({E[k]:.3g})" for k in big))
    print("   largest |found-expected| over all",len(keys),"strings:"," ".join(f"{k}:{z[k]-E.get(k,0):+.1e}" for k in bad[:4]))
    print("   largest third-order coefficients:"," ".join(f"{k}:{s[k]:+.3f}" for k in sorted(keys,key=lambda k:-abs(s[k]))[:top]))
    sys.stdout.flush(); return max(abs(z[k]-E.get(k,0)) for k in keys)
if __name__=="__main__":
    good=True; L4=[.02,.015,.01,.005]
    if sys.argv[1]=="small":
        S2=Space(2); S4=Space(4)
        for name,nt,links,field,wrong in (("Z link",2,[("Z",0,1,1.)],True,0),("X link",2,[("X",0,1,1.)],True,0),
            ("Z link without the field correction: the fields of the link remain",2,[("Z",0,1,1.)],False,0),
            ("WRONG X link without the two bonds of strength 2",2,[("X_no2",0,1,1.)],True,1),("WRONG Z link with a single bond",2,[("Z_1bond",0,1,1.)],True,1),
            ("ring of four tetrahedra with an outer pair, s=0.3",4,[("Z",0,1,1.),("Z",2,3,1.),("X",0,3,.3),("Z",1,2,.3)],True,0)):
            d=run(name,nt,links,L4,40 if nt==2 else 30,field=field,sp=S2 if nt==2 else S4); t=d>.1 if wrong else d<1e-4
            print("   ","PASS" if t else "FAIL",f"largest deviation {d:.1e}"+(" (refused)" if wrong and t else "")); good&=t
    else:
        s=.3; links=[("X",0,1,1.),("Z",0,2,1.),("X",4,5,1.),("Z",3,4,1.),("X",0,4,s),("Z",2,3,s)]
        d=run("24 spins: three tetrahedra of each of two cells, inner links and both outer links, s=0.3",6,links,[.01,.005,.0025],10,sp=Space(6),top=8)
        good=d<1e-5; print("   ","PASS" if good else "FAIL","largest deviation %.1e"%d)
    print("RESULT","ALL PASS" if good else "FAILED"); sys.exit(not good)

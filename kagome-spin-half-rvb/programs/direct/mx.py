"""Exact extremes in every total spin J, value of the relaxation of Lemma 1 at the exact extreme vector, optimum of Lemma 1. Halves: rvb.py.
Patch = middle row (points of the triangular lattice) and rows above and below. usage: see __main__"""
import sys,os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/../../code'); from cells import *
lg=lambda *a:print(*a,flush=True); T0=time.time()
# rows: dict b -> (amin,amax) in points (a,b); e_0 goes from (0,0) to (1,0)
PAT={'3':{0:(0,1),1:(-1,1),-1:(0,2)}, '343':{0:(-1,2),1:(-1,1),-1:(0,2)}, '34':{0:(-1,2),1:(-1,1)}, '232':{0:(0,2),1:(0,1),-1:(1,2)},'242':{0:(-1,2),1:(-1,1),-1:(0,2)},
 '4':{0:(-1,1),1:(-2,1),-1:(-1,2)},'4b':{0:(0,2),1:(-1,2),-1:(0,3)},'32':{0:(0,1),1:(-1,1),2:(-1,0),-1:(0,2),-2:(1,2)},'54':{0:(-1,2),1:(-2,2),2:(-2,1),-1:(-1,3),-2:(0,3)},
 '43':{0:(-1,1),1:(-2,1),2:(-2,0),-1:(-1,2),-2:(0,2)},'432':{0:(-1,1),1:(-2,1),2:(-2,0),3:(-2,-1),-1:(-1,2),-2:(0,2),-3:(1,2)},'323':{0:(0,1),1:(-1,1),2:(-1,0),3:(-2,0),-1:(0,2),-2:(1,2),-3:(1,3)}}
def win(rows,name,gmax=9,closed=()):
    """cells of w=e_0 above and below the line; name S or L0..L2 as in cells.py"""
    pts={(a,b) for b,(x,y) in rows.items() for a in range(x,y+1)}; Q={fc(p) for p in pts}; V={v for f in Q for v in face(f)}
    inner=[ek(k) for k in range(-6,7) if set(ek(k))<=V]; ahead=[e for e in inner if e[0][0]>=0]; bonds=ahead[:gmax]; cut=set(ahead[gmax:])
    if name=='S': cut|=lin((0,0),3)
    else:
        j=int(name[1]); p=(-j,0); cut|=(lin((0,0),3,j) if j else set())|lin(p,2)|lin(p,5)
    def comp(v):
        D={v}; st=[v]
        while st:
            x=st.pop()
            for u in nbs(x):
                if u in V and u not in D and edge(u,x) not in cut and edge(u,x) not in bonds: D.add(u); st.append(u)
        return D
    return comp((0,1)),comp((0,-1)),cut,bonds
class Pair:
    def __init__(s,pat,name,gmax=9,rc=None,log=lambda *a:None):
        U,L,cut,bonds=win(PAT[pat] if isinstance(pat,str) else pat,name,gmax); s.g=g=len(bonds)
        if rc is None: U1,L1,c1,b1=win(PAT[pat],name,1); rc=sqrt(balance(Half(U1,c1,b1,1.))*balance(Half(L1,c1,b1,1.)))
        s.rc=rc; s.hu,s.hl=Half(U,cut,bonds,rc),Half(L,cut,bonds,rc); s.nu,s.nl=s.hu.n,s.hl.n; s.ou=Ops(s.hu,[rc]*g,log=log); s.ow=Ops(s.hl,[rc]*g,log=log); s.ol=s.ow.transposed(); s.CT,s.CE=forms(s.ou,0); s.i0=s.ou.idx[0][('N'*g,0)]
        s.st={}
        for k in s.ou.ops: s.st[k]=({x:np.stack([A[x] for _,A in s.ou.ops[k]]) for x in s.ou.ops[k][0][1]},{x:np.stack([A[x] for _,A in s.ow.ops[k]]) for x in s.ow.ops[k][0][1]})
from functools import lru_cache
@lru_cache(None)
def coef(J,j,jt,jp,jtp,k):
    """<J| (j jt) | sum_q A_q x B_q^T | (jp jtp)> for unit reduced elements, <j m|A_q|jp mp> = cg(jp mp k q j m), B^T element cg(jt mt k q jtp mtp)"""
    M=J%2 if J%2 else 0; z=0.
    for m in range(-j,j+1,2):
        mt=M-m
        if abs(mt)>jt: continue
        for mp in range(-jp,jp+1,2):
            mtp=M-mp
            if abs(mtp)>jtp: continue
            q=m-mp
            if abs(q)>k: continue
            z+=cg(j,m,jt,mt,J,M)*cg(jp,mp,k,q,j,m)*cg(jt,mt,k,q,jtp,mtp)*cg(jp,mp,jtp,mtp,J,M)
    return z
class KJ:
    """matrix-free T and E in the sector of total spin J (doubled)"""
    def __init__(s,p,J):
        s.p=p; s.J=J; s.sec=[(j,jt) for j in p.ou.mul for jt in p.ow.mul if abs(j-jt)<=J<=j+jt and (j+jt+J)%2==0]; s.terms=[]
        for k,(A,B) in p.st.items():
            for (j,jt) in s.sec:
                for (jp,jtp) in s.sec:
                    if (j,jp) in A and (jtp,jt) in B:
                        c=coef(J,j,jt,jp,jtp,k)
                        if abs(c)>1e-12: s.terms.append((k,j,jt,jp,jtp,c))
        s.shape={(j,jt):(p.ou.mul[j],p.ow.mul[jt]) for j,jt in s.sec}; s.dim=sum(a*b for a,b in s.shape.values())
    def app(s,X,cts):
        """list of coefficient dicts -> list of results"""
        out=[{x:np.zeros(sh,F4) for x,sh in s.shape.items()} for _ in cts]
        for k,j,jt,jp,jtp,c in s.terms:
            A,B=s.p.st[k][0][j,jp],s.p.st[k][1][jtp,jt]; Y=A@X[jp,jtp]; n=len(Y)      # n x mu_j x mt_jtp
            for o,ct in zip(out,cts):
                w=(c*ct[k]).astype(F4); nz=np.nonzero(w)[0]
                if len(nz): o[j,jt]+=np.tensordot((w[nz,None,None]*Y[nz]).transpose(1,0,2).reshape(Y.shape[1],-1),B[nz].reshape(-1,B.shape[2]),1)
        return out
def dot(x,y): return sum(float((x[a]*y[a]).sum(dtype=float)) for a in x)
def lincomb(c,V): return {a:sum(F4(t)*v[a] for t,v in zip(c,V)) for a in V[0]}
def extreme(K,sign,it=200,tol=2e-6,seed=0,x=None):
    """largest theta: sign E x = theta T x; returns value, x"""
    rnd=np.random.default_rng(seed); p=K.p; CE={k:sign*c for k,c in p.CE.items()}; app=lambda X:K.app(X,[CE,p.CT])
    x=x or {a:rnd.normal(size=sh).astype(F4) for a,sh in K.shape.items()}; Ax,Bx=app(x); P=None; old=9.
    for q in range(it):
        th=dot(x,Ax)/dot(x,Bx); r=lincomb([1,-th],[Ax,Bx]); Ar,Br=app(r); V,AV,BV=[x,r],[Ax,Ar],[Bx,Br]
        if P: V.append(P[0]); AV.append(P[1]); BV.append(P[2])
        nr=[1/sqrt(dot(v,v)+1e-30) for v in V]; d=np.diag(nr); Ga=np.array([[dot(v,w) for w in AV] for v in V]); Gb=np.array([[dot(v,w) for w in BV] for v in V]); Ga=d@(Ga+Ga.T)@d/2; Gb=d@(Gb+Gb.T)@d/2
        e,U=np.linalg.eigh(Gb); ke=e>1e-6*e[-1]; W=U[:,ke]/np.sqrt(e[ke]); la,Y=np.linalg.eigh(W.T@Ga@W); c=d@(W@Y[:,-1]); c0=c.copy(); c0[0]=0
        P=(lincomb(c0,V),lincomb(c0,AV),lincomb(c0,BV)); x,Ax,Bx=lincomb(c,V),lincomb(c,AV),lincomb(c,BV)
        if q>8 and abs(la[-1]-old)<tol*abs(la[-1]): break
        old=la[-1]
    return float(la[-1]),lincomb([1/sqrt(dot(x,x))],[x]),q

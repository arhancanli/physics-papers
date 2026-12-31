"""PROGRAM 1, counting, middle step (31 Dec 2026): from the stored solutions STEM.00.npz.. of smat4.py (elements of box.py) to the arrays of count1.py/count2.py: S, residuals (with the error of the border rows), all Gram matrices <y_i^a,y_j^b>, Gram matrices of D1, D2.
Functions at the 30 Gauss points of every cell (products of polynomials of degree 13: exact). usage: arrays1.py POTS BORDERS n M m STEM OUT.npz"""
import sys, os, hashlib; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
def nodes_of(n,m):                                         # Leja points on the edge of Omega_n (as in smat4.py)
    y0,y1=(-.3,.3) if n==0 else (-.35,.3); c=(complex(.25,y0),complex(.25,y1),complex(-.1,y1),complex(-.1,y0)); ed=np.concatenate([a+(b-a)*np.arange(200)/200 for a,b in zip(c,c[1:]+c[:1])]); o=[ed[0]]
    while len(o)<m: o.append(ed[np.argmax(np.sum(np.log(np.abs(ed[:,None]-np.array(o)[None])+1e-300),axis=1))])
    return np.array(o)
def reduced(co):                                           # the matrix Xt of Core.disc: reduced coordinates -> Zernike coefficients and s
    L,np_,p=co.L,co.np_,co.p; D=L*np_+p; rest=np.array([a*np_+i for a in range(L) for i in range(2,np_)]+list(range(L*np_,D))); piv=np.array([a*np_+i for a in range(L) for i in range(2)]); iE=np.linalg.inv(co.E[:,piv]); X=np.zeros((D,D)); X[rest,np.arange(len(rest))]=1; Ex=np.c_[co.E,np.zeros((2*L,p))]; X[piv,:len(rest)]=-iE@Ex[:,rest]; X[piv,len(rest):]=iE; return X
if __name__=="__main__":
    pot=Pot(sys.argv[1]); n,M,m=map(int,sys.argv[3:6]); bo=[np.pad(x,((0,0),(M-32,M-32),(0,0))) for x in borders(sys.argv[2],n)]; co=Core(pot,n,M,.8,36.,43.,border=bo,wphi=8.); print(co.bind()); no=nodes_of(n,m); p,L=co.p,co.L; F=["%s.%02d.npz"%(sys.argv[6],i) for i in range(m)]; Z=[np.load(f) for f in F]; w=np.array([1/np.prod(a-np.delete(no,i)) for i,a in enumerate(no)]); K=1/(1+no[:,None]-1j*pot.om*co.j[None]); X=reduced(co)
    for i,q in enumerate(Z): assert "l" not in q.files or abs(complex(q["l"])-no[i])<1e-12
    YG=np.zeros((m,m,p,p),complex); G1=np.zeros((p,p),complex); G2=G1.copy(); S=np.array([q["s"] for q in Z]); R=np.sqrt(np.array([q["r"] for q in Z])**2+np.array([(8.*float(q["d"]))**2*p for q in Z])[:,None])
    for c in range(-1,co.nc):
        if c<0: U=np.array([np.einsum("ani,anp->iap",co.R,(X@q["x000"])[:L*co.np_].reshape(L,co.np_,p))*np.sqrt(pot.ws)[:,None,None] for q in Z])
        else: et=co.et[c]; t0=co.T0*np.r_[1,et,np.ones(co.nb),1,et]*np.sqrt(co.w*et)[:,None]; U=np.array([(lambda x: np.einsum("ib,bap->iap",t0[:,:len(x)//L],x.reshape(-1,L,p)))(q["x%03d"%(c+1)]) for q in Z])
        V=U.reshape(m,-1,p); YG+=np.einsum("iqa,jqb->ijab",V.conj(),V,optimize=True)
        for G,k in ((G1,np.ones_like(K)),(G2,K)): D=np.einsum("i,ia,iqap->qap",w,k,U,optimize=True).reshape(-1,p); G+=D.conj().T@D
    np.savez(sys.argv[7],no=no,S=S,R=R,YG=YG,G1=G1,G2=G2); print("RESULT arrays1 n=%d M=%d m=%d: largest residual %.2e, |D1| %s, sha256 of the solutions %s: PASS"%(n,M,m,R.max(),np.sqrt(np.diag(G1).real),hashlib.sha256("".join(hashlib.sha256(open(f,"rb").read()).hexdigest() for f in F).encode()).hexdigest()[:16]))

# infinite cylinder, circumference A cells: generating function sum_S y^|S| ||Phi_S||^2 ; y = zeta^(-1/2)
# mode F: a vison at every vacancy (fermionic electrons, pair function K) ; mode B: no signs
from kag import *
import numpy as np, sys
def tri_t():
    t=np.zeros((3,3,3)); t[0,0,0]=1; r=2**-.5
    for x,y,z in((1,2,r),(2,1,-r)): t[x,y,0]=z; t[0,x,y]=z; t[y,0,x]=z   # a->b , b->c , c->a
    return t
t=tri_t(); D=np.einsum('abc,def->adbecf',t,t).reshape(9,9,9)
used=np.array([(l//3!=0)+(l%3!=0) for l in range(9)])
g=np.zeros((2,3,3)); 
for s in(1,2): g[s-1,0,s]=g[s-1,s,0]=1
M0=np.einsum('sac,sbd->abcd',g,g).reshape(9,9)          # occupied site: [label below/left, label above/right]
Ms=(-1.)**used[:,None]*M0                                 # with the sign (-1)^(use on first side), ket and bra
Mv=np.zeros((9,9)); Mv[0,0]=1
def row(psi,A,y,F,bottom=False):
    """psi[P, L_0..L_{A-1}] : labels in the DOWN triangles above the c sites of the row below"""
    out=np.zeros_like(psi); N=9**A
    for P in range(2):
        if not psi[P].any(): continue
        for b0 in range(9):                              # own label of b_{A-1} in its up triangle (left), fixed
            # v[dP, cnt, bond, remaining L ..., done]
            v=np.zeros((2,2,9,N)); 
            m=(Ms if (F and P) else M0)[b0]; 
            v[0,0]+=m[:,None]*psi[P].reshape(1,N); v[1,1 if False else 0]+=y*Mv[b0][:,None]*psi[P].reshape(1,N)
            # b_{A-1}: hexagon index A-1, no crossing in this row
            for i in range(A):
                w=v.reshape(2,2,9,9,N//9)
                w=np.einsum('pcblr,abl->pcar',w,D,optimize=True)        # down triangle (a_i , b_{i-1} , c below)
                x=np.einsum('pcar,ae->pcer',w,M0,optimize=True)         # site a_i : down label a , up label e
                z=y*np.einsum('pcar,ae->pcer',w,Mv,optimize=True)
                x[::-1]+= (z if i==0 else z[:,::-1])                     # vacancy a_i : counts for c_i and later, a_0 for none
                x=np.einsum('pcer,ebk->pcbkr',x,D,optimize=True)        # up triangle (a_i,b_i,c_i)
                n=np.empty_like(x); n[:,0]=np.einsum('pbkr,kl->pblr',x[:,0],M0,optimize=True)
                n[:,1]=np.einsum('pbkr,kl->pblr',x[:,1],Ms if F else M0,optimize=True)
                u=y*np.einsum('pcbkr,kl->pcblr',x,Mv,optimize=True); n+=u[::-1,::-1]   # vacancy c_i : counts for later c
                x=n.transpose(0,1,2,4,3).reshape(2,2,9,N)                # new label goes to the end
                if i<A-1:
                    n=np.einsum('pcbr,be->pcer',x,M0,optimize=True); n+=y*np.einsum('pcbr,be->pcer',x,Mv,optimize=True)[::-1,::-1]
                    v=n
                else: v=x
            for d in range(2): out[(P+d)%2]+=v[d,:,b0].sum(0).reshape(psi[0].shape)
    guard(); return out
def finite(A,B,y,F):
    """open cylinder with B rows: no site below the first row, the c sites of the last row belong to one triangle"""
    psi=np.zeros((2,9**A)); psi[0,0]=1
    for _ in range(B): psi=row(psi,A,y,F)
    return psi[0,0]                                       # own label 0 above = used below or empty
def exact(A,B,tw):
    T=Torus(A,B+1); keep=[z for z in range(T.V) if z%(3*(B+1))//3<B]
    down=[t for t in T.tri]; r={z:i for i,z in enumerate(keep)}; V=len(keep); gg=np.zeros((V,V))
    for (p,q),(tt,v) in T.bonds.items():
        if p in r and q in r:
            jp,jq=(p%(3*(B+1)))//3,(q%(3*(B+1)))//3
            if abs(jp-jq)>1: continue
            if p%3==2 and jp==B-1 and jq==0 and B>1: continue
            if jp==0 and q%3==2 and jq==B-1 and B>1: continue
            x=v
            if tw==2: x=1 if p in r else 1
            if tw==1 and tt%2==1 and tt//2//(B+1)==0 and 1 in (p%3,q%3): x=-v     # bonds of b_{A-1} in the down triangle at a_0
            gg[r[p],r[q]]=gg[r[q],r[p]]=x
    w=[1.]
    if tw==2:                                             # no signs: sum over packings of oriented singlets, spins in site order
        bb=[(r[p],r[q]) for p,q in T.bonds if p in r and q in r and gg[r[p],r[q]]]
        for k in range(1,V//2+1):
            amp={}
            for Dm in packings(V,bb,k):
                for b in itertools.product((0,1),repeat=k):
                    c=[0]*V;z=1
                    for (x,yy),e in zip(Dm,b): c[x]=1+e;c[yy]=2-e;z*=1-2*e
                    c=tuple(c);amp[c]=amp.get(c,0)+z
            w.append(sum(v*v for v in amp.values())/2**k)
        return V,w
    for k in range(1,V//2+1):
        s=0
        for U in itertools.combinations(range(V),k):
            m=np.ones(V);m[list(U)]=0;R=gg[list(U)]*m; s+=np.linalg.det(R@R.T)
        w.append(s/2**k)
    return V,w
if sys.argv[1]=="test":
    A,B=2,2
    for y in(.7,.3):
        ex=[sum(w[k]*y**(V-2*k) for k in range(len(w))) for V,w in(exact(A,B,0),exact(A,B,1),exact(A,B,2))]
        print("y",y,"transfer F",finite(A,B,y,True),"B",finite(A,B,y,False),"exact: K, K with the other flux, no signs",ex)
else:
    A=int(sys.argv[2]); F=sys.argv[1]=="F"; last=None
    for y in [float(s) for s in sys.argv[3:]]:
        val=[]
        for yy in(y*.97,y*1.03):
            psi=np.zeros((2,9**A)); psi[0,0]=1; 
            if last is not None: psi=last.copy()
            lam=0
            for it in range(400):
                n=row(row(psi,A,yy,F),A,yy,F); l=np.linalg.norm(n); n/=l
                if abs(l/max(lam,1e-300)-1)<1e-9 and it>5: break
                psi,lam=n,l
            last=n; val.append(np.log(l)/(6*A))
        d=(val[1]-val[0])/np.log(1.03/.97); print(f"{sys.argv[1]} A={A} y={y} delta={d:.5f} delta/y={d/y:.4f} F={(1-d)/4*y:.5f} F/delta={(1-d)/4*y/d:.4f} it={it}",flush=True)
print("peak MB",peak())

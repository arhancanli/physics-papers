"""Program 1 for the explicit torus size at x=1 (exact integers and fractions; no eigenvalues, no momentum space).
Star lattice on the plane. Site = (i,j,d,a): unit triangle (i,j,d) (d=0 up, 1 down), a = edge number, counterclockwise.
Outputs: (1) moments of the vortex-free operator h0 (x=1) at a site; (2) certified numbers lam[d] >= Christoffel function at 0 of degree d,
from a polynomial P(E)=prod(1-E^2/r_i) with rational r_i>0, integral of P^2 computed exactly from the moments;
(3) shortest closed walks with odd winding about a triangle / a twelve-gon (breadth-first search on the double cover);
(4) the sums S = sum over outer bonds of one colour of lam[d(bond, defect)]."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, json, collections, math
from fractions import Fraction as Fr
import numpy as np
S3=3**.5
def corners(i,j,d): return [(i,j),(i+1,j),(i,j+1)] if d==0 else [(i+1,j),(i+1,j+1),(i,j+1)]
def edge(i,j,d,a): P=corners(i,j,d); return tuple(sorted((P[a],P[(a+1)%3])))
def outer(s):
    i,j,d,a=s; e=edge(*s)
    for (k,l) in ([(i,j-1),(i,j),(i-1,j)] if d==0 else [(i,j+1),(i,j),(i+1,j)]):
        for b in range(3):
            if edge(k,l,1-d,b)==e: return (k,l,1-d,b)
    raise RuntimeError(s)
def colour(s):                       # 0: edge parallel to a1, 1: parallel to a2, 2: parallel to a2-a1
    (p,q),(r,t)=edge(*s); return {(1,0):0,(0,1):1,(1,-1):2,(-1,1):2}[(r-p,t-q)]
cart=lambda x,y:(x+y/2,y*S3/2)
centre=lambda i,j,d:cart(i+(1+d)/3,j+(1+d)/3)
def moments(M):                      # mu[2n] of h0 at a site, h0=iA, A=2*(signs); returns integers mu/4^n for B=A/2
    v={(0,0,0,0):1}; mu=[1]
    for n in range(M):
        w=collections.defaultdict(int)
        for (i,j,d,a),c in v.items():
            w[(i,j,d,(a+1)%3)]-=c; w[(i,j,d,(a+2)%3)]+=c     # (B v)(k)=sum_j B_kj v_j, B_{a,a+1}=+1
            o=outer((i,j,d,a)); w[o]+=(-c if d==0 else c)    # B_{up,down}=+1, so B_{down,up}=-1
        v={k:c for k,c in w.items() if c}
        mu.append(sum(c*c for c in v.values()))              # |B^n delta|^2 = <(iB)^{2n}>
    return mu
def christoffel(mu,mmax):            # y=E^2/4 ; measure nu with moments mu[n]; lam_{2m} from rational roots
    import mpmath as mp; mp.mp.dps=60; out=[Fr(1)]
    for m in range(1,mmax+1):
        # extremal polynomial at y=0: minimise int P^2, P(0)=1  -> P = 1 + sum_{k>=1} c_k y^k, normal equations
        G=mp.matrix(m,m); b=mp.matrix(m,1)
        for a in range(1,m+1):
            b[a-1]=-mu[a]
            for c in range(1,m+1): G[a-1,c-1]=mu[a+c]
        c=mp.lu_solve(G,b); r=mp.polyroots([c[k] for k in range(m-1,-1,-1)]+[1],maxsteps=500,extraprec=400)
        assert all(abs(mp.im(z))<mp.mpf(10)**-20 and mp.re(z)>0 for z in r)
        R=[Fr(int(mp.nint(mp.re(z)*2**60)),2**60) for z in r]; assert len(set(R))==m
        P=[Fr(1)]
        for z in R: P=[(P[k] if k<len(P) else 0)-(P[k-1]/z if k else 0) for k in range(len(P)+1)]
        Q=[Fr(0)]*(2*m+1)
        for a,x in enumerate(P):
            for c_,y in enumerate(P): Q[a+c_]+=x*y
        out.append(sum(q*mu[k] for k,q in enumerate(Q)))
    return out                        # out[m] = int P^2 dmu with deg_E P = 2m
def cover_dist(face,R):
    """shortest closed walk through each site with odd winding about the face; face=('t',i,j,d) or ('p',i,j).
    The cut: a half line from the face to infinity, crossing a set of graph edges; parity = number of crossings."""
    if face[0]=='t': c0=np.array(centre(*face[1:]))
    else: c0=np.array(cart(*face[1:]))
    u=np.array([math.cos(0.1234),math.sin(0.1234)]); nrm=np.array([-u[1],u[0]])
    def pos(s):                       # true embedding, sites pulled towards edge midpoints
        P=corners(*s[:3]); q=P[s[3]],P[(s[3]+1)%3]; m=(np.array(cart(*q[0]))+np.array(cart(*q[1])))/2; z=np.array(centre(*s[:3])); return z+0.7*(m-z)
    B=[(i,j,d,a) for i in range(-R,R+1) for j in range(-R,R+1) for d in (0,1) for a in range(3)]; ix={s:k for k,s in enumerate(B)}
    X=np.array([pos(s) for s in B])-c0; side=X@nrm; al=X@u
    def crosses(p,q):
        if (side[p]>0)==(side[q]>0): return 0
        t=side[p]/(side[p]-side[q]); return int(al[p]+t*(al[q]-al[p])>0)
    nb=[[] for _ in B]
    for k,s in enumerate(B):
        i,j,d,a=s
        for t in ((i,j,d,(a+1)%3),(i,j,d,(a+2)%3),outer(s)):
            if t in ix: q=ix[t]; nb[k].append((q,crosses(k,q)))
    def rho(k,cap):                   # bfs from (k,0) to (k,1)
        D={(k,0):0}; Q=collections.deque([(k,0)])
        while Q:
            z=Q.popleft(); dz=D[z]
            if dz>cap: return 10**6
            for q,c in nb[z[0]]:
                y=(q,z[1]^c)
                if y not in D:
                    D[y]=dz+1
                    if y==(k,1): return dz+1
                    Q.append(y)
        return 10**6
    def rho_red(k,cap):
        """shortest class of closed walks at k with odd winding whose sum does not vanish identically: inside a triangle a segment a->b of m steps
        contributes chi^m (T0^m)_{ab}, which is 0 for m odd, a=b. So a segment is: stay (0 steps), a->b directly (1), a->c->b (2)."""
        import heapq
        inn=[[(q,c) for q,c in nb[z] if B[q][:3]==B[z][:3]] for z in range(len(B))] if not hasattr(rho_red,'inn') else rho_red.inn; rho_red.inn=inn
        out_=[next(((q,c) for q,c in nb[z] if B[q][:3]!=B[z][:3]),None) for z in range(len(B))] if not hasattr(rho_red,'out') else rho_red.out; rho_red.out=out_
        D={(k,0,0):0}; H=[(0,k,0)]                 # states: (site, sheet, parity of the length) at the start of a segment; odd total length cancels by reversal
        best=10**6
        while H:
            dz,z,sh=heapq.heappop(H)
            if dz>D.get((z,sh,dz&1),10**9) or dz>=best or dz>cap: continue
            ends=[(z,sh,0)]
            if len(inn[z])==2:
                (p,c1),(q,c2)=inn[z]; cpq=next(c for y,c in inn[p] if y==q)
                ends+=[(p,sh^c1,1),(q,sh^c2,1),(q,sh^c1^cpq,2),(p,sh^c2^cpq,2)]
            for y,s2,m in ends:
                if y==k and s2==1 and (dz+m)%2==0: best=min(best,dz+m)
                if out_[y] is not None:
                    t,c=out_[y]; e=dz+m+1; n=(t,s2^c,e&1)
                    if e<D.get(n,10**9): D[n]=e; heapq.heappush(H,(e,t,s2^c))
        return best
    def rho_bond(k,q,c,cap):          # shortest closed walk with odd winding that uses the bond k->q
        D={(q,c):0}; Q=collections.deque([(q,c)])
        while Q:
            z=Q.popleft(); dz=D[z]
            if z==(k,1): return dz+1
            if dz>cap: return 10**6
            for r,e in nb[z[0]]:
                y=(r,z[1]^e)
                if y not in D: D[y]=dz+1; Q.append(y)
        return 10**6
    return B,ix,nb,rho,rho_red,c0
if __name__=="__main__":
    mu=moments(26); lam=christoffel(mu,12); print("moments of (h0/2)^2 at a site:",mu[:8]); print("lam_d (certified upper bounds, d=0,2,4,..):",["%.5f"%float(z) for z in lam])

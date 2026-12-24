"""One square and one dimer, written separately from plaquette_ball.py and dimer_ball.py (no common code).
Part 1, exact integers only: number of eigenvalues below a rational number = sign changes of the leading principal minors (Bareiss elimination).
  Proves for the nine U: at mu_0 = (E4-E2)/2 the kernel of k is spanned by |4> and |2>, both simple, with two and four electrons and S^z = 0; the gap is at
  least the number printed; the dimer has the unique ground state with two electrons and at least the gap printed.
Part 2, double precision: the second-order numbers of the contact and of the two dimer contacts from the full spaces of 8 and 6 sites, and the d-wave sign.
usage: plaquette_integer.py [control]      control: U = 5, where a square with three electrons is lower; must be refused."""
import sys
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from fractions import Fraction as Fr
def fock(n,nu,nd):
    c=lambda k:[sum(1<<i for i in t) for t in itertools.combinations(range(n),k)]
    return [(u<<n)|d for u in c(nu) for d in c(nd)]            # orbital: site i spin s -> bit i + n*(1-s)
def hop(b,ix,i,j):                                              # c^+_i c_j
    r,c,v=[],[],[]
    for k,x in enumerate(b):
        if x>>j&1:
            y=x^(1<<j); s=bin(y>>(j+1)).count("1")
            if not y>>i&1:
                s+=bin(y>>(i+1)).count("1"); z=y|(1<<i)
                if z in ix: r.append(ix[z]); c.append(k); v.append((-1)**s)
    return sp.csr_matrix((v,(r,c)),shape=(len(b),)*2,dtype=int)
def hopsum(n,b,bonds):
    ix={x:k for k,x in enumerate(b)}; M=sp.csr_matrix((len(b),)*2,dtype=int)
    for (i,j,t) in bonds:
        for s in (0,1): h=hop(b,ix,i+n*s,j+n*s); M=M+t*(h+h.T)
    return M
dbl=lambda n,b,S: np.array([sum((x>>i&1)&(x>>(i+n)&1) for i in S) for x in b])
RING=[(0,1,-1),(1,2,-1),(2,3,-1),(3,0,-1)]
def below(H2,lam):      # H2 = 2H integer matrix, lam Fraction: eigenvalues of H below lam, exact
    q=2*lam; M=[[int(v)*q.denominator for v in r] for r in H2]
    for i in range(len(M)): M[i][i]-=q.numerator
    prev,neg,sg,n=1,0,1,len(M)
    for k in range(n):
        pv=M[k][k]
        if pv==0: raise ArithmeticError("zero minor")
        s=1 if pv>0 else -1
        if s!=sg: neg+=1
        sg=s
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*pv-M[i][k]*M[k][j])//prev
        prev=pv
    return neg
def bracket(H2,x):      # lowest eigenvalue simple and in (lo,hi)
    lo,hi=Fr(round((x-1e-9)*2**40),2**40),Fr(round((x+1e-9)*2**40),2**40)
    assert below(H2,lo)==0 and below(H2,hi)==1; return lo,hi
def unit(n,bonds,U2,kern):   # kern = list of (nu,nd) carrying the kernel; returns brackets
    S={(a,b):fock(n,a,b) for a in range(n+1) for b in range(n+1)}
    H={k:(2*hopsum(n,b,bonds).toarray()+U2*np.diag(dbl(n,b,range(n)))) for k,b in S.items()}
    return S,H
if __name__=="__main__":
    print("U    E2          E4          mu0        g(exact lower bound)  dimer gap>=   X         v        a        w     D/s parity")
    for U2 in ([10] if "control" in sys.argv else range(1,10)):
        U=U2/2; S,H=unit(4,RING,U2,None); ev={k:np.linalg.eigvalsh(M/2) for k,M in H.items()}
        l4,h4=bracket(H[2,2],ev[2,2][0]); l2,h2=bracket(H[1,1],ev[1,1][0]); mu=(float(l4+h4)/2-float(l2+h2)/2)/2; e0=float(l2+h2)-float(l4+h4)/2
        lv=sorted((ev[k][j]-mu*sum(k)-e0,k) for k in ev for j in range(len(ev[k])))
        g=Fr(int(lv[2][0]*.999*2**30),2**30)
        for k in H:
            if k[0]<k[1]: continue                              # spin flip
            N=sum(k); m=[(a-b)/2*N+2*b2-a2+g for a,b,a2,b2 in itertools.product((l4,h4),(l2,h2),(l4,h4),(l2,h2))]
            c=[below(H[k],t) for t in (min(m),max(m))]; 
            if c!=([1,1] if k in((2,2),(1,1)) else [0,0]): print('REFUSED at U=%.1f, sector %s: eigenvalues below the gap: %s'%(U,k,c)); sys.exit(1)
        # dimer, exact: levels at the brackets of mu0
        Sd,Hd=unit(2,[(0,1,-1)],U2,None); evd=np.linalg.eigvalsh(Hd[1,1]/2)[0]; dl,dh=bracket(Hd[1,1],evd)
        dg=min(np.linalg.eigvalsh(M/2)[1 if k==(1,1) else 0]-mu*sum(k) for k,M in Hd.items())-(evd-2*mu); G=Fr(int(dg*.999*2**30),2**30)
        for k in Hd:
            N=sum(k); m=[(a-b)/2*(N-2)+d+G for a,b,d in itertools.product((l4,h4),(l2,h2),(dl,dh))]
            c=[below(Hd[k],t) for t in (min(m),max(m))]; assert c==([1,1] if k==(1,1) else [0,0]),(U,k,c)
        # part 2
        v={}; 
        for N,k in ((4,(2,2)),(2,(1,1))): w_,V=np.linalg.eigh(H[k]/2); v[N]=(dict(zip(S[k],V[:,0])),w_[0])
        vd=dict(zip(Sd[1,1],np.linalg.eigh(Hd[1,1]/2)[1][:,0]))
        def prod(A,na,B,nb):                                    # product vector; kernel states are even, so no sign problem
            n=na+nb; out={}
            for x,a in A.items():
                for y,b in B.items():
                    xu,xd=x>>na,x&((1<<na)-1); yu,yd=y>>nb,y&((1<<nb)-1)
                    # reorder: orbitals of the unit A (up, down) then B  ->  order used by fock: (down A, down B, up A, up B)
                    s=(-1)**((bin(xu).count("1"))*(bin(yd).count("1")))
                    out[((xu|(yu<<na))<<n)|(xd|(yd<<na))]=a*b*s
            return out
        def second(states,na,nb,bA,bB,con):
            n=na+nb; res={}
            for tot in {t for _,t in states}:
                b=fock(n,*tot); ix={x:i for i,x in enumerate(b)}
                bonds=bA+[(i+na,j+na,t) for i,j,t in bB]
                K=(hopsum(n,b,bonds)+U*sp.diags(dbl(n,b,range(n)).astype(float))-mu*sum(tot)*sp.identity(len(b))).tocsc()
                T=hopsum(n,b,[(i,j+na,-1) for i,j in con]).tocsr(); vec=[]
                for st,t in states:
                    if t!=tot: continue
                    z=np.zeros(len(b)); 
                    for x,a in st.items(): z[ix[x]]=a
                    vec.append(z)
                E=vec[0]@(K@vec[0]); assert all(abs(K@z-E*z).max()<1e-8 for z in vec)
                # restrict to odd-odd
                mA=sum(1<<i for i in range(na))*(1+(1<<n)); odd=np.array([bin(x&mA).count("1")&1 for x in b],bool)
                Ko=(K-E*sp.identity(len(b)))[odd][:,odd].tocsc(); lu=sl.splu(Ko); TV=[(T@z) for z in vec]; assert all(abs(t[~odd]).max()<1e-12 for t in TV)
                res[tot]=np.array([[-(p[odd]@lu.solve(q[odd])) for q in TV] for p in TV])
            return res
        a4,a2=v[4][0],v[2][0]
        r=second([(prod(a4,4,a4,4),(4,4)),(prod(a2,4,a4,4),(3,3)),(prod(a4,4,a2,4),(3,3)),(prod(a2,4,a2,4),(2,2))],4,4,RING,RING,[(1,0),(2,3)])
        e44=r[4,4][0,0]; e22=r[2,2][0,0]; e24=r[3,3][0,0]; X=r[3,3][0,1]; assert abs(r[3,3][0,0]-r[3,3][1,1])<1e-6*abs(e24)
        sgn=np.sign(X); V=e44+e22-2*e24; a=(e22-e44)/2
        # d-wave: matrix elements of the bond pair operators, and rotation eigenvalue through them
        def pairop(i,j):
            t=0
            for x,c in a4.items():
                for (p,q) in ((i+4*1,j),):                      # c_{j dn} c_{i up}
                    if x>>p&1 and x>>q&1:
                        y=x^(1<<p); s=bin(y>>(p+1)).count("1"); z=y^(1<<q); s+=bin(z>>(q+1)).count("1"); t+=(-1)**s*c*a2.get(z,0)
            return t
        B=[pairop(i,(i+1)%4)+pairop((i+1)%4,i) for i in range(4)]; w=sum((-1)**i*B[i] for i in range(4)); sw=sum(B); os=max(abs(pairop(i,i)) for i in range(4))
        ap=[]
        for con in ([(0,0)],[(i,0) for i in range(4)]):
            q=second([(prod(a4,4,vd,2),(3,3)),(prod(a2,4,vd,2),(2,2))],4,2,RING,[(0,1,-1)],con); ap.append(q[2,2][0,0]-q[3,3][0,0])
        print("%.1f %.7f %.7f %.7f  %.6f (exact)   %.4f (exact) %10.5f %.6f %9.5f %.4f  s-wave %.1e onsite %.1e | sigma(c=0) %.5f  a'one %.6f a'all %.6f | |a|/|X| %.5f"%(U,v[2][1],v[4][1],mu,float(g),float(G),X,V/2/abs(X),a,abs(w),abs(sw),os,-a/(2*(1+V/2/abs(X))*abs(X)),ap[0],ap[1],abs(a/X)),flush=True)
        # X sign is meaningful only relative to the sign of w x w (real vectors: b_x^* b_y with the SAME |2>,|4> on both plaquettes)
    print("RESULT part 1 exact: ground states and gaps of square and dimer hold for all nine U; part 2 double precision")

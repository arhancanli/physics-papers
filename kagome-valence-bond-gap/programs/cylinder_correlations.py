# Spin correlations at tau = 1/2 on infinitely long honeycomb cylinders with a chain of three spins on every edge, circumference 2, 3, 4 cells: exact contraction of the double layer, floating point.
# Virtual states of an edge seen from a vertex: 0 = arrow in, spin up; 1 = arrow in, spin down; 2 = arrow out. Last part: the vertex gates that remove the singlets commute.
import numpy as np, json, resource, os, sys
def guard(limit=100):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>limit: print('STOP memory %.0f MB'%m,flush=True); os._exit(3)
    return m
tau=0.5; r2=2**-.5
V=np.zeros((3,3,3)); V[2,2,2]=1
for p in ((0,1,2),(1,2,0),(2,0,1)):           # singlet [e_p0 e_p1] anticlockwise, third edge out
    for s,t,c in ((0,1,r2),(1,0,-r2)):
        ix=[2,2,2]; ix[p[0]]=s; ix[p[1]]=t; V[tuple(ix)]=c
W=np.einsum('abc,xyz->axbycz',V,V).reshape(9,9,9)
def edge(M,sz=False,tw=1):                     # rows: index at the A end, columns: index at the B end
    sg=np.diag([.5,-.5]) if sz else np.eye(2); E=np.zeros((9,9))
    for x in range(3):
        for y in range(3):
            if (x<2)==(y<2): continue
            for x2 in range(3):
                for y2 in range(3):
                    if (x2<2)==(y2<2): continue
                    v,v2=int(x==2),int(x2==2)
                    E[3*x+x2,3*y+y2]=M[v][v2]*sg[min(x,y),min(x2,y2)]*(tw if v!=v2 else 1)
    return E
one=[[1,tau],[tau,1]]
site={'a':[[1,tau],[tau,0]],'c':[[0,-tau],[-tau,0]],'b':[[0,tau],[tau,1]],'sum':one}
def column(psi,n,tw=1,ins=None):
    """psi[l1..ln]: indices at the B ends (left column) of the legs. ins: dict bond -> edge matrix; bonds ('l',y), ('u',y)=A_yB_y, ('d',y)=A_{y+1}B_y."""
    ins=ins or {}; E0=edge(one); get=lambda b: ins.get(b,E0)
    t=psi
    for y in range(n): t=np.moveaxis(np.tensordot(get(('l',y)),t,(1,y)),0,y)
    # t[l..] at A ends; state tensor: axes [c, d, l_y.., r_1..]; c=d initially = down leg of A_0
    t=np.multiply.outer(np.eye(9),t)
    for y in range(n):
        # axes: c d l_y rest ; A order (up,left,down)
        t=np.tensordot(W,t,((1,2),(2,1)))               # up, c, rest
        t=np.tensordot(get(('u',y)),t,(0,0))            # index at B: down leg of B_y
        t=np.tensordot(W,t,(2,0))                       # B order (right,up,down): right, up, c, rest
        E=get(('d',y)); 
        if y==n-1 and tw!=1: E=E*TW
        t=np.tensordot(E,t,(1,1))                       # index at A_{y+1}: down leg ; axes d, right, c, rest
        t=np.moveaxis(t,1,-1)                           # d, c, rest, r_y
        t=np.moveaxis(t,1,0)                            # c, d, rest..., r_y
    return np.trace(t,axis1=0,axis2=1)
def arrow_diff():
    T=np.ones((9,9))
    for x in range(3):
        for x2 in range(3):
            if (x<2)!=(x2<2): T[3*x+x2,:]=-1
    return T
TW=arrow_diff()
def close(L,n):                                        # norm: L (B ends) . edges . R (A ends), R = L rotated by 180 degrees
    return L
def expect(L,R,n):
    t=L
    for y in range(n): t=np.moveaxis(np.tensordot(edge(one),t,(1,y)),0,y)
    return float(np.sum(t*np.transpose(R,tuple(range(n))[::-1])))
def dominant(n,par,tw):
    ein=np.zeros(9); ein[0]=ein[4]=1; eout=np.zeros(9); eout[8]=1
    L=np.array(1.0)
    for y in range(n): L=np.multiply.outer(L, ein if (y==0 and par) else eout)
    lam=0
    for it in range(60):
        L2=column(column(L,n,tw),n,tw); l2=np.abs(L2).max(); d=np.abs(L2/l2-L).max(); L=L2/l2
        if d<1e-15: break
    return L,l2,d
if len(sys.argv)>1: NS=[int(sys.argv[1])]
else: NS=[2,3,4]
allok=True
# comparison with correlation_tests.py: honeycomb torus of 2 x 3 cells, all coverings with weight one
def torus(insA,insB,ny=3):
    tot=0.
    shape=(9,)*ny
    for k in range(9**ny):
        e=np.zeros(9**ny); e[k]=1
        t=column(column(e.reshape(shape),ny,1,insA),ny,1,insB); tot+=t.reshape(-1)[k]
    return tot
def bond(m):      # edge number of the torus H in correlation_tests.py -> column x, bond
    x,y,k=m//9,(m%9)//3,m%3
    return (x,('u',y)) if k==0 else (x,('d',y)) if k==1 else ((x+1)%2,('l',y))
Z=torus({},{})
for i,j in ((0,3),(0,8),(0,15),(1,28),(2,33),(4,41),(0,53),(3,40)):
    ins=[{},{}]
    for q in (i,j): x,b=bond(q//3); ins[x][b]=edge(site['acb'[q%3]],True)
    print("REF %d %d %.17g"%(i,j,3*torus(ins[0],ins[1])/Z))
for n in NS:
    secs={}; 
    for par in (0,1):
        for tw in (1,-1):
            L,l2,d=dominant(n,par,tw); R=L
            C1=L
            if n%2: C1=column(L,n,tw)                  # odd n: parity alternates; one more column so that L.R fits
            nn=expect(C1,R,n) if True else 0
            if abs(nn)<1e-300: secs[(par,tw)]=None; continue
            N=[]; t=L
            # correlation of the spin on bond b0 of column 0 with every site of columns 0..rmax
            rmax=8+(n%2)*0
            b0=('u',0); t0=column(L,n,tw,{b0:edge(site['a'],True)}); plain=column(L,n,tw)
            out=[]; tot=0.
            for r in range(0,rmax+1):
                # normalisation: total number of columns must have the parity that fits the right vector
                def finish(v,extra): 
                    for _ in range(extra): v=column(v,n,tw)
                    return expect(v,R,n)
                ncol=r+1; extra=(ncol%2) if n%2==0 else (ncol+1)%2
                if n%2==0: extra=0
                Zr=finish(plain,extra); best=0
                for b in [(k,y) for y in range(n) for k in 'lud']:
                    if r==0:
                        if b==b0: continue
                        f=lambda M: finish(column(L,n,tw,{b0:edge(site['a'],True),b:edge(M,True)}),extra)
                    else:
                        f=lambda M: finish(column(prev,n,tw,{b:edge(M,True)}),extra)
                    vals=[3*f(site[q])/Zr for q in 'acb']; best=max(best,max(map(abs,vals)))
                    if r==0 and b[0]=='l': pass
                    tot+=sum(vals)*(1 if r==0 else 1)
                out.append(best)
                if r==0: prev=t0
                else: prev=column(prev,n,tw)
                plain=column(plain,n,tw)
            # nearest-neighbour energies (diagonal in one chain): <S.S> of sites a of two ring bonds at A_0
            Zr=finish(column(L,n,tw),0 if n%2==0 else 0)
            loc=3*finish(column(L,n,tw,{('u',0):edge(site['a'],True),('l',0):edge(site['a'],True)}),0)/Zr
            secs[(par,tw)]=(out,loc,d); guard()
    good=[v for v in secs.values() if v]
    m=np.max([v[0] for v in good],axis=0); locs=[v[1] for v in good]
    dl=[max(0,2*r-2) for r in range(len(m))]            # honeycomb distance of the edges at column distance r is at least 2r-2
    bd=[81/8*(8/9)**x for x in dl]
    print(f"n={n} ({9*n} spins per ring), sectors {len(good)}, convergence {max(v[2] for v in good):.0e}")
    print("   column distance r, max |<S_i.S_j>| over sites and sectors:"," ".join(f"{r}:{x:.2e}" for r,x in enumerate(m)))
    print("   ratio per column:"," ".join(f"{m[r+1]/m[r]:.4f}" for r in range(1,len(m)-1)),"| proved bound per column (8/9)^2=0.7901; bound respected:",all(x<=b for x,b in zip(m,bd)))
    print("   nearest-neighbour <S.S> in the sectors: spread %.3e, values"%(max(locs)-min(locs))," ".join(f"{x:.8f}" for x in locs))
    allok&=all(x<=b for x,b in zip(m,bd))
# toric-code map: vertex gates of two vertices with a common edge commute (arrow x spin on 5 edges, dimension 1024) and send singlets to up-up
def gate(es,N=5):
    # u on two spins: singlet -> up up, orthogonal
    s=np.array([0,1,-1,0])*r2; o=np.eye(4)[0]; w=s-o; u=np.eye(4)-2*np.outer(w,w)/(w@w)
    U=np.zeros((4**N,4**N))
    for idx in range(4**N):
        d=[(idx>>(2*k))&3 for k in range(N)]
        inn=[e for e,sd in es if (d[e]>>1)==sd]
        if len(inn)!=2: U[idx,idx]=1; continue
        c=[k for k in range(3) if es[k][0] not in inn][0]; i,j=es[(c+1)%3][0],es[(c+2)%3][0]
        q=2*(d[i]&1)+(d[j]&1)
        for q2 in range(4):
            if u[q2,q]!=0:
                e=list(d); e[i]=(d[i]&2)|(q2>>1); e[j]=(d[j]&2)|(q2&1)
                U[sum(x<<(2*k) for k,x in enumerate(e)),idx]+=u[q2,q]
    return U
U=gate([(0,0),(1,0),(2,0)]); X=gate([(0,1),(3,0),(4,0)])
c=np.abs(U@X-X@U).max(); un=np.abs(U@U.T-np.eye(1024)).max()
print("vertex gates: commutator %.1e, unitarity %.1e"%(c,un)); allok&=c<1e-12 and un<1e-12
print("RESULT cylinder_correlations","OK" if allok else "FAIL","MB %.0f"%guard())

# Spin correlations of the ground states at tau = 1/2, one spin 1/2 per site, by literal transition graphs of all coverings. No strand rule is used for the values.
# (1) three spins of a down triangle: matrix elements of each single spin between the four chain states
# (2) two tori with 54 spins: K = kagome torus of 6 x 3 cells with the bond pattern, H = honeycomb torus of 2 x 3 cells with a chain of three spins on every edge.
#     For every pair of coverings and every pair of sites on different edges with a non-zero matrix element of S_i.S_j: both edges belong to one strand, or to one common singlet.
# (3) largest |<S_i.S_j>| against the distance of the edges: in the four ground states, in any ground state, in any superposition of coverings
# (4) lines REF: a few values in the sum of all coverings on H, for the comparison with cylinder_correlations.py
import itertools, collections, resource
import numpy as np
SQ=2**-.5; up=[np.array([1.,0]),np.array([0,1.])]; sing=((np.kron(up[0],up[1])-np.kron(up[1],up[0]))*SQ).reshape(2,2)
# (1) sites p, r, q: arrow to a: p free, singlet from the middle r to q; arrow to b: q free, singlet from the middle r to p
st={('a',s):np.einsum('i,jk->ijk',up[s],sing).ravel() for s in (0,1)}; st.update({('b',s):np.einsum('ji,k->ijk',sing,up[s]).ravel() for s in (0,1)})
sig=[np.array([[0,1],[1,0]],complex)/2,np.array([[0,-1j],[1j,0]])/2,np.array([[1,0],[0,-1]],complex)/2]; I2=np.eye(2); m={}
for i,name in enumerate('prq'):
    for v,w in itertools.product('ab',repeat=2):
        fac=[]
        for s in sig:
            op=np.eye(1)
            for k in range(3): op=np.kron(op,s if k==i else I2)
            M=np.array([[st[v,x]@op@st[w,y] for y in (0,1)] for x in (0,1)]); c=np.vdot(s,M)/np.vdot(s,s); assert abs(M-c*s).max()<1e-14; fac.append(c.real)
        assert max(fac)-min(fac)<1e-14; m[name,v,w]=round(fac[0],12)+0.
el=lambda v,w:' '.join('%g'%m[n,v,w] for n in 'prq')
print("CHAIN overlap %g ; spin at p, r, q: equal arrows a: %s ; equal arrows b: %s ; different arrows: %s"%(st['a',0]@st['b',0],el('a','a'),el('b','b'),el('a','b')))
assert (el('a','a'),el('b','b'),el('a','b'))==('1 0 0','0 0 1','0.5 -0.5 0.5')
def analyse(name,downs,rot,reps):
    """downs: list of (p,r,q,a,b): sites p, r, q of an edge, p in the triangle a, q in the triangle b; rot[v]: the three edges at v, anticlockwise"""
    n=len(downs); N=3*n; site=[s for d in downs for s in d[:3]]; ix={s:i for i,s in enumerate(site)}; assert len(ix)==N; ends=[d[3:] for d in downs]
    adj=collections.defaultdict(set); ori={}
    def bond(p,q): adj[p].add(q); adj[q].add(p); ori[p,q]=1; ori[q,p]=-1
    for e in range(n): bond(3*e,3*e+1); bond(3*e+1,3*e+2)
    own=lambda v,e:3*e if ends[e][0]==v else 3*e+2
    for v,r in rot.items():
        for k in range(3): bond(own(v,r[k]),own(v,r[(k+1)%3]))
    un=set(range(N)); cov=[]
    def rec(cur):
        if not un: cov.append(dict(cur)); return
        s=min(un,key=lambda q:(len(adj[q]&un),q)); un.discard(s)
        for w in sorted(adj[s]&un): un.discard(w); rec(cur+[(s,w),(w,s)]); un.add(w)
        un.add(s)
    rec([]); nc=len(cov); assert nc==2**(len(rot)//2+1)
    arrow=[tuple(1 if D[3*e+1]==3*e+2 else 0 for e in range(n)) for D in cov]; ia={a:i for i,a in enumerate(arrow)}          # 1: arrow to a
    fs=set()
    for v in rot:
        for e in rot[v]:
            c=[];u,g=v,e
            while True:
                c.append(g); u=ends[g][0] if ends[g][1]==u else ends[g][1]; g=rot[u][(rot[u].index(g)+1)%3]
                if (u,g)==(v,e): break
            fs.add(frozenset(c)); assert len(c)==6
    assert len(fs)==len(rot)//2; cl=[-1]*nc; k=0
    for i in range(nc):
        if cl[i]>=0: continue
        S=[i];cl[i]=k
        while S:
            a=arrow[S.pop()]
            for f in fs:
                j=ia[tuple(b^(e in f) for e,b in enumerate(a))]
                if cl[j]<0: cl[j]=k; S.append(j)
        k+=1
    assert k==4 and all(cl.count(j)==nc//4 for j in range(4))
    d=np.full((len(rot),)*2,99); vi={v:i for i,v in enumerate(rot)}; np.fill_diagonal(d,0)
    for a,b in ends: d[vi[a],vi[b]]=d[vi[b],vi[a]]=1
    for x in range(len(rot)): d=np.minimum(d,d[:,[x]]+d[[x],:])
    de=lambda e,f:min(d[vi[u],vi[w]] for u in ends[e] for w in ends[f])
    G=np.zeros((nc,nc)); T=np.zeros((len(reps),N,nc,nc)); nz=0
    for i,D in enumerate(cov):
        for j,E in enumerate(cov):
            lab=[None]*N; nl=0; sg=1; groups=[]
            for s in range(N):
                if lab[s] is not None: continue
                u=s;t=0;g=[]
                while True:
                    lab[u]=(nl,t); g.append(u); u=(D if t==0 else E)[u]; t^=1
                    if u==s: break
                for x in g[::2]: sg*=ori[x,D[x]]*ori[x,E[x]]
                nl+=1; groups.append(g)
            G[i,j]=sg*2.**(nl-N//2); par={}
            def find(x):
                while par.setdefault(x,x)!=x: x=par[x]
                return x
            for e in range(n):
                if arrow[i][e]!=arrow[j][e]: par[find(ends[e][0])]=find(ends[e][1])
            bel=[find(ends[e][0] if arrow[i][e]!=arrow[j][e] or arrow[i][e] else ends[e][1]) for e in range(n)]
            for g in groups:
                es={x//3 for x in g}
                if len(es)>1: assert len({bel[e] for e in es})==1; nz+=1
            for a,s in enumerate(reps):
                for x in groups[lab[s][0]]: T[a,x,i,j]=G[i,j]*(.75 if lab[x][1]==lab[s][1] else -.75)
    w,U=np.linalg.eigh(G); assert w[0]>.5; hi=(U/np.sqrt(w))@U.T; C=np.array([[1. if cl[i]==k else 0. for i in range(nc)] for k in range(4)]); GC=C@G@C.T; w4,U4=np.linalg.eigh(GC); h4=(U4/np.sqrt(w4))@U4.T
    best=collections.defaultdict(lambda:[0.,0.,0.]); one=np.ones(nc)
    for a,s in enumerate(reps):
        tot=np.zeros(4)
        for x in range(N):
            M=T[a,x]; c=np.diag(C@M@C.T)/np.diag(GC); tot+=c if x!=s else .75
            if x==s: continue
            D=de(s//3,x//3) if s//3!=x//3 else -1; b=best[D]; b[0]=max(b[0],abs(c).max()); b[1]=max(b[1],abs(np.linalg.eigvalsh(h4@(C@M@C.T)@h4)).max()); b[2]=max(b[2],abs(np.linalg.eigvalsh(hi@M@hi)).max())
            if D>=1: assert b[2]<=81/8*(8/9)**D
        assert abs(tot).max()<1e-10                                  # total spin zero
    print("%s: %d coverings, smallest eigenvalue of the overlap matrix %.4f, transition loops on more than one edge: %d, each inside one strand or one singlet"%(name,nc,w[0],nz))
    for D in sorted(best): print("%s distance %d: one class %.8f  any ground state %.8f  any superposition %.8f"%((name,D)+tuple(best[D])))
    if name=='H':
        Z=one@G@one
        for i,j in ((0,3),(0,8),(0,15),(1,28),(2,33),(4,41),(0,53),(3,40)): print("REF %d %d %.17g"%(i,j,one@T[reps.index(i),j]@one/Z))
    print("  memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
# K: up triangle (x,y) with sites (x,y,0..2) anticlockwise, colour (x-y) mod 3 = 0: a, 1: b, 2: c; down triangle (x,y,1), (x+1,y,0), (x+1,y-1,2)
M1,M2=6,3; col=lambda s:(s[0]-s[1])%3; downs=[]
for x in range(M1):
    for y in range(M2):
        z={col(s):s for s in [(x,y,1),((x+1)%M1,y,0),((x+1)%M1,(y-1)%M2,2)]}; downs.append((z[0],z[2],z[1],z[0][:2],z[1][:2]))
at={s:e for e,z in enumerate(downs) for s in (z[0],z[2])}; rot={(x,y):[at[x,y,k] for k in range(3)] for x in range(M1) for y in range(M2) if (x-y)%3!=2}
cell=[3*e+k for e in range(len(downs)) for k in range(3) if downs[e][k][1]==0 and downs[e][k][0]<3]; assert len(cell)==9
analyse('K',downs,rot,cell)
# H: B(x,y) joined to A(x,y), A(x,y+1), A(x+1,y); edge number 9x+3y+k
downs=[((x,y,k,'p'),(x,y,k,'r'),(x,y,k,'q'),('A',)+[(x,y),(x,(y+1)%3),((x+1)%2,y)][k],('B',x,y)) for x in range(2) for y in range(3) for k in range(3)]
e=lambda x,y,k:9*(x%2)+3*(y%3)+k; rot={('A',x,y):[e(x,y,0),e(x-1,y,2),e(x,y-1,1)] for x in range(2) for y in range(3)}; rot.update({('B',x,y):[e(x,y,0),e(x,y,2),e(x,y,1)] for x in range(2) for y in range(3)})
analyse('H',downs,rot,[0,1,2,3,4,5,6,7,8])
print("RESULT correlation_tests OK")

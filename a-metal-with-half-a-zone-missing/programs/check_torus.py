# Second check, written separately from the statements of the paper (floating point). Usage: check_torus.py a, b or c
# Part 1: torus with 3 x 2 sites and 12 links. C_x = 1 on the row y=0 and the column x=2 (the space of Theorem 1 (iv)),
#         all states of the link ends at the two other sites (0,1),(1,1). Random two-moment A(S,E), random O.
# Part 2: parities, orbits, momentum pi on larger tori. Part 3: Theorem 2 on three sites, random electron Hamiltonian.
import numpy as np, scipy.sparse as sp, itertools, resource, sys
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(20270101)
bad = 0
def peak(w=''):
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
    if m > 280: print("memory limit", m, w); sys.exit(3)
    return m
def say(ok, text, control=False):
    global bad
    good = (not ok) if control else ok
    if not good: bad += 1
    print(("ok   " if good else "BAD  ")+("CONTROL fails as it must: " if control and good else "")+text, flush=True)
sx = np.array([[0,1],[1,0]])/2.; sz = np.diag([.5,-.5]); isy = np.array([[0,1],[-1,0]])/2.  # isy = i s^y, real
I2 = np.eye(2)
# ---------- link ends: directions 0=+x 1=-x 2=+y 3=-y ----------
up, dn = np.eye(2)
T = [np.kron(up,up), (np.kron(up,dn)+np.kron(dn,up))/2**.5, np.kron(dn,dn)]
def V(a):
    a = sorted(a)
    if len(a) == 1: return I2.copy()
    f = [d for d in a if (d^1) not in a][0]; e = [d for d in a if d != f]
    cols = []
    for lst in ([(2/3.)**.5,T[0],dn],[-(1/3.)**.5,T[1],up]), ([(1/3.)**.5,T[1],dn],[-(2/3.)**.5,T[2],up]):
        v = np.zeros((2,2,2))
        for c,t,s in lst:
            w = c*np.einsum('ab,c->abc', t.reshape(2,2), s)      # axes e0,e1,f
            v += np.transpose(w, [[e[0],e[1],f].index(d) for d in a])
        cols.append(v.reshape(-1))
    return np.array(cols).T
odd = [a for r in (1,3) for a in itertools.combinations(range(4), r)]
VV = {a: V(a) for a in odd}
def tot(s, k): return sum(np.kron(np.kron(np.eye(2**j), s), np.eye(2**(k-1-j))) for j in range(k))
err = max(np.abs(tot(s,len(a))@VV[a]-VV[a]@s).max() for a in odd for s in (sx,sz,isy))
err = max(err, max(np.abs(VV[a].T@VV[a]-I2).max() for a in odd))
say(err < 1e-12 and len(odd) == 8, f"(F): eight isometries, total spin of the ends V_a = V_a sigma/2: error {err:.0e}")
# ---------- torus ----------
class Torus:
    def __init__(s, X, Y):
        s.X, s.Y, s.n = X, Y, X*Y
        s.h = lambda x,y: 2*((x%X)+X*(y%Y)); s.v = lambda x,y: s.h(x,y)+1
        s.site = lambda x,y: (x%X)+X*(y%Y)
        s.ends = {}
        for y in range(Y):
            for x in range(X): s.ends[s.site(x,y)] = [s.h(x,y), s.h(x-1,y), s.v(x,y), s.v(x,y-1)]
        s.plaq = []
        for y in range(Y):
            for x in range(X):
                c = {s.site(x,y):(0,2), s.site(x+1,y):(1,2), s.site(x+1,y+1):(1,3), s.site(x,y+1):(0,3)}
                s.plaq.append((c, (1<<s.h(x,y))|(1<<s.v(x+1,y))|(1<<s.h(x,y+1))|(1<<s.v(x,y))))
    def a(s, m, x): return tuple(d for d in range(4) if m>>s.ends[x][d] & 1)
L = Torus(3,2)
par = lambda m, links: sum(m>>l & 1 for l in links) % 2
class Space:   # free: sites with all states of their ends; the others are at C=1. Extra factor: the spin S at site (0,1)
    def __init__(s, free, keep):
        s.free = free
        s.ms = [m for m in range(1<<12) if all(len(L.a(m,x))%2 for x in range(6) if x not in free) and keep(m)]
        s.dim = {m: [2**len(L.a(m,x)) if x in free else 2 for x in range(6)]+[2] for m in s.ms}
        s.off, t = {}, 0
        for m in s.ms: s.off[m] = t; t += int(np.prod(s.dim[m]))
        s.N = t
    def E(s, m, x, o):                       # the spin E-hat on site x in occupation m
        if x not in s.free: return o
        a = L.a(m,x)
        return VV[a]@o@VV[a].T if len(a)%2 else np.zeros((2**len(a),)*2)
    def op(s, terms):                        # terms(m) yields (m', [factor per site]+[S factor], coefficient)
        ind, dat, ptr = [], [], [np.zeros(1,np.int32)]; last = 0     # columns of one m after the other (csc)
        for m in s.ms:
            acc = {}
            for m2, fac, c in terms(m):
                if m2 not in s.off: continue
                M = sp.csr_matrix(np.array([[c]]))
                for f in fac: M = sp.kron(M, sp.csr_matrix(f), format='csr')
                acc[m2] = acc[m2]+M if m2 in acc else M
            r, c, d = [], [], []
            for m2, M in acc.items():
                M.eliminate_zeros(); M = M.tocoo()
                r.append(M.row+s.off[m2]); c.append(M.col); d.append(M.data)
            M = sp.coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c))), shape=(s.N,int(np.prod(s.dim[m])))).tocsc(); del acc, r, c, d
            ind.append(M.indices.astype(np.int32)); dat.append(M.data); ptr.append((M.indptr[1:]+last).astype(np.int32)); last += M.nnz
        ptr = np.concatenate(ptr); ind = np.concatenate(ind); dat = np.concatenate(dat)
        M = sp.csr_matrix((dat, ind, ptr), shape=(s.N,s.N)); M.sort_indices()       # the transpose, equal to the operator since all are symmetric
        peak(f'operator with {M.nnz} nonzeros, dimension {s.N}'); return M
# random A(S,E) in normal form, real: list of ({site: matrix}, S matrix, coefficient)
A = []
for x in range(6):
    A += [({x:sx}, I2, .25*rng.normal()), ({x:sz}, I2, .25*rng.normal())]
    for y in range(x):
        if (x+y)%2 == 0 and (y,x) != (3,5): continue      # fewer pairs, for memory
        for p in (sx,sz):
            for q in (sx,sz): A.append(({x:p,y:q}, I2, .5*rng.normal()))
        A.append(({x:isy,y:isy}, I2, .5*rng.normal()))
f1 = L.site(0,1); f2 = L.site(1,1)
J = .9
A += [({f1:sx},sx,J), ({f1:sz},sz,J), ({f1:isy},isy,-J), ({},sx,.2), ({},sz,-.13), ({0:sx,f1:sz,4:sx}, I2, .8), ({2:isy,f2:isy,3:sz}, sz, -1.1)]
def smallA(drop=()):
    H = np.zeros((128,128))
    for t,s,c in A:
        if any(x in drop for x in t): continue
        M = np.array([[c]])
        for x in range(6): M = np.kron(M, t.get(x, I2))
        H += np.kron(M, s)
    return H
eA = np.linalg.eigvalsh(smallA()); E0 = eA[0]
low = min(np.linalg.eigvalsh(smallA(D))[0] for r in range(1,7) for D in itertools.combinations(range(6), r))
say(low >= E0-1e-12, f"defects: lowest level of A_D over all 63 sets D is {low:.4f} >= E_0 = {E0:.4f}")
K1, K2 = .7, .45
def termsH(s, K1=K1, K2=K2):
    def g(m):
        one = [np.eye(d) for d in s.dim[m]]
        for t,sS,c in A: yield m, [s.E(m,x,t[x]) if x in t else one[x] for x in range(6)]+[sS], c
        for x in s.free:
            a = L.a(m,x); P = VV[a]@VV[a].T if len(a)%2 else 0*one[x]
            yield m, one[:x]+[one[x]-P]+one[x+1:], K1
        yield m, one, K2/2*6
        for c,dp in L.plaq:
            m2, fac = m^dp, list(one); dead = False
            for x in c:
                if x in s.free:
                    a, b = L.a(m,x), L.a(m2,x)
                    if len(a)%2 == 0: dead = True; break
                    fac[x] = VV[b]@VV[a].T
            if not dead: yield m2, fac, -K2/2
    return g
def termsO(s, link, x, dx, y, dy, F, strength):   # F: random symmetric 10 x 10 on (empty, 4 spin states) x S
    def emb(m, z, d, o):                     # o (2x2) on end d of site z
        a = L.a(m,z); k = a.index(d); return np.kron(np.kron(np.eye(2**k), o), np.eye(2**(len(a)-1-k)))
    def create(m2, z, d, v):                 # from occupation without end d to m2 with it
        a = L.a(m2,z); k = a.index(d); return np.kron(np.kron(np.eye(2**k), v.reshape(2,1)), np.eye(2**(len(a)-1-k)))
    U = [np.outer(p,q) for p in (up,dn) for q in (up,dn)]
    def g(m):
        one = [np.eye(d) for d in s.dim[m]]
        if m>>link & 1:
            for i in range(4):
                for j in range(4):
                    o = F[2+2*i:4+2*i, 2+2*j:4+2*j]
                    fac = list(one); e = [up,dn]
                    fac[x] = emb(m,x,dx,np.outer(e[i>>1],e[j>>1])); fac[y] = emb(m,y,dy,np.outer(e[i&1],e[j&1]))
                    yield m, fac[:6]+[o], strength
            m2 = m^(1<<link)
            for j in range(4):
                fac = list(one); fac[x] = create(m,x,dx,[up,dn][j>>1]).T; fac[y] = create(m,y,dy,[up,dn][j&1]).T
                yield m2, fac[:6]+[F[0:2, 2+2*j:4+2*j]], strength
        else:
            yield m, one[:6]+[F[0:2,0:2]], strength
            m2 = m^(1<<link)
            for i in range(4):
                fac = list(one); fac[x] = create(m2,x,dx,[up,dn][i>>1]); fac[y] = create(m2,y,dy,[up,dn][i&1])
                yield m2, fac[:6]+[F[2+2*i:4+2*i, 0:2]], strength
    return g
F = rng.normal(size=(10,10)); F = (F+F.T)/2
cutQ = [L.h(1,0), L.h(1,1)]; cutQ2 = [L.v(0,0), L.v(1,0), L.v(2,0)]
PART = sys.argv[1]      # a: Theorem 1; b: its control; c: larger tori, Theorem 2, hexagon (three runs, for memory)
if PART == 'a':
    res = {}
    for q in (0,1):
        for q2 in (0,1):
            s = Space([f1,f2], lambda m: par(m,cutQ) == q and par(m,cutQ2) == q2)
            H = s.op(termsH(s)); O = s.op(termsO(s, L.h(0,1), f1, 0, f2, 1, F, 1.))
            z = rng.normal(size=(2,s.N)); sym = max(abs(z[0]@(M@z[1])-z[1]@(M@z[0])) for M in (H,O))
            w, v = eigsh(H, k=14, which='SA', tol=1e-11, ncv=60); i = np.argsort(w); w, v = w[i], v[:,i]
            o = v[:,:4].T@(O@v[:,:4])
            w3 = [np.sort(eigsh(H+g*O, k=10, which='SA', tol=1e-11, ncv=60, return_eigenvectors=False)) for g in (1.,6.)]
            res[q,q2] = (w, o, w3, sym, s.N, H.nnz); del H, O, v; peak()
    k = list(res); r0 = res[k[0]]
    print("     sector dimensions", [res[j][4] for j in k], "nonzeros", r0[5], "symmetry error %.0e" % max(res[j][3] for j in k))
    cut = E0+min(K1,2*K2); want = eA[eA < cut-1e-9]
    e1 = max(np.abs(res[j][0][res[j][0] < cut-1e-9]-want).max() if (res[j][0] < cut-1e-9).sum() == len(want) else 9 for j in k)
    say(e1 < 1e-8 and len(want) < 14, f"Theorem 1 (i): {len(want)} levels below E_0+min(K1,2K2), the same in each of four sectors and in A: error {e1:.0e}")
    e2 = max(np.abs(np.abs(res[j][1])-np.abs(r0[1])).max() for j in k)
    say(e2 < 1e-7 and np.abs(r0[1]).max() > .1, f"Theorem 1 (iii): 4 x 4 matrix elements (moduli) of a random O on two sites, link and S are equal in the four sectors: error {e2:.0e}")
    sh = np.abs(r0[2][1][0]-r0[0][0])
    e3 = max(np.abs(res[j][2][g]-r0[2][g]).max() for j in k for g in (0,1))
    say(e3 < 1e-8 and sh > .5, f"Theorem 1 (iv): ten lowest levels of H+O, |O| = {np.abs(np.linalg.eigvalsh(F)).max():.1f} and {6*np.abs(np.linalg.eigvalsh(F)).max():.1f}, equal in four sectors: error {e3:.0e} (ground level moves by {sh:.2f})")
if PART == 'b':
    # control: O on both links of the column x=0, a region that closes around the torus (O keeps occupations, so Q and Q' stay good)
    fr = [L.site(0,0), L.site(0,1)]; lev = []
    G = F.copy(); G[:2,2:] = 0; G[2:,:2] = 0; G2 = rng.normal(size=(10,10)); G2 = (G2+G2.T)/2; G2[:2,2:] = 0; G2[2:,:2] = 0
    for q in (0,1):
        s = Space(fr, lambda m: par(m,cutQ) == q and par(m,cutQ2) == 0)
        H = s.op(termsH(s)); w0 = np.sort(eigsh(H, k=3, which='SA', tol=1e-11, ncv=40, return_eigenvectors=False))
        H = H+s.op(termsO(s, L.v(0,0), fr[0], 2, fr[1], 3, G, 3.)); H = H+s.op(termsO(s, L.v(0,1), fr[1], 2, fr[0], 3, G2, 3.))
        w1 = np.sort(eigsh(H, k=3, which='SA', tol=1e-11, ncv=40, return_eigenvectors=False)); lev.append((w0,w1)); n = s.N; del H; peak('control')
    say(np.abs(lev[0][0]-lev[1][0]).max() < 1e-8 and abs(lev[0][0][0]-E0) < 1e-8, f"with the column x=0 free (dimension {n} per sector) H alone has equal levels in the sectors of Q, the lowest is E_0")
    sp1 = np.abs(lev[0][1]-lev[1][1]).max()
    say(sp1 < 1e-6, f"(iv) with O on a region that closes around the torus: levels in the two sectors of Q differ by {sp1:.4f}", control=True)
if PART == 'c':
    # ---------- part 2 ----------
    def rank(rows):
        piv = {}
        for r in rows:
            while r:
                h = r.bit_length()-1
                if h in piv: r ^= piv[h]
                else: piv[h] = r; break
        return len(piv)
    good = True; wrong = False
    for X,Y in ((4,3),(3,4),(4,5),(6,3),(4,4),(6,5),(3,6)):
        t = Torus(X,Y); g = [p[1] for p in t.plaq]
        star = [sum(1<<l for l in t.ends[x]) for x in range(t.n)]
        good &= rank(g) == t.n-1 and rank(star) == t.n-1 and 2*t.n-(t.n-1)-(t.n-1) == 2
        m = 0                                      # one odd pattern: pair sites along a path
        order = [t.site(x if y%2 == 0 else X-1-x, y) for y in range(Y) for x in range(X)]
        for i in range(0,t.n,2):
            l = [l for l in t.ends[order[i]] if l in t.ends[order[i+1]]][0]; m ^= 1<<l
        good &= all(len(t.a(m,x))%2 for x in range(t.n))
        col = sum(1<<t.v(0,y) for y in range(Y)); row = sum(1<<t.h(x,0) for x in range(X))
        cx = lambda x: [t.h(x,y) for y in range(Y)]; cy = [t.v(x,0) for x in range(X)]
        seen = set()
        for mm in (m, m^col, m^row, m^col^row):
            for p in g:
                if rng.random() < .5: mm ^= p
            seen.add((par(mm,cx(1)), par(mm,cy)))
            tm = sum(1<<t.h(x+1,y) for x in range(X) for y in range(Y) if mm>>t.h(x,y)&1)+sum(1<<t.v(x+1,y) for x in range(X) for y in range(Y) if mm>>t.v(x,y)&1)
            good &= (par(tm,cx(1))+par(mm,cx(1))) % 2 == Y % 2
            wrong |= (par(tm,cx(1))+par(mm,cx(1))) % 2 != X % 2
        good &= len(seen) == 4
    say(good, "seven tori from 4 x 3 to 6 x 5: ranks (four orbits), four values of (Q,Q'), T Q = (-1)^{L_y} Q T")
    say(not wrong, "T Q = (-1)^{L_x} Q T for the first direction", control=True)
    # ---------- part 3: three sites, electrons (4 states) x S x E per site, complex ----------
    def fermi(n):
        a = np.array([[0,1],[0,0]]); Z = np.diag([1,-1]); out = []
        for i in range(2*n):
            M = sp.identity(1)
            for j in range(2*n): M = sp.kron(M, a if j == i else (Z if j < i else np.eye(2)))
            out.append(M.tocsr())
        return out
    n = 3; cf = fermi(n); pau = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    def spin(k):
        return [sp.kron(sp.kron(sp.identity(2**k), p/2), sp.identity(2**(2*n-1-k))).tocsr() for p in pau]
    Id, Is = sp.identity(4**n), sp.identity(4**n)
    c = [sp.kron(x, Is).tocsr() for x in cf]
    S = [[sp.kron(Id,o).tocsr() for o in spin(2*x)] for x in range(n)]; E = [[sp.kron(Id,o).tocsr() for o in spin(2*x+1)] for x in range(n)]
    s = [[sum(.5*p[i,j]*(c[2*x+i].getH()@c[2*x+j]) for i in range(2) for j in range(2)) for p in pau] for x in range(n)]
    dot = lambda a,b: sum(a[i]@b[i] for i in range(3))
    cross = lambda a,b: [a[1]@b[2]-a[2]@b[1], a[2]@b[0]-a[0]@b[2], a[0]@b[1]-a[1]@b[0]]
    num = [c[2*x].getH()@c[2*x]+c[2*x+1].getH()@c[2*x+1] for x in range(n)]
    dbl = [c[2*x].getH()@c[2*x]@c[2*x+1].getH()@c[2*x+1] for x in range(n)]
    h1 = rng.normal(size=(6,6))+1j*rng.normal(size=(6,6)); h1 = (h1+h1.conj().T)/2     # random hopping with spin-orbit terms
    Hel = sum(h1[i,j]*(c[i].getH()@c[j]) for i in range(6) for j in range(6))+.8*sum(dbl)+.5*num[0]@num[1]
    one = sp.identity(16**n).tocsr()
    def theorem2(De, J, Jp, flip=1.):
        R = np.sqrt(De**2+J**2+Jp**2-De*J-De*Jp-J*Jp); th = .5*np.angle(De-(J+Jp)/2+1j*np.sqrt(3)/2*(J-Jp))
        u = R/2+(J+Jp-2*De)/4; g = min(De,R,(De+J+Jp+R)/2); W = one
        for x in range(n):
            Xx = dot(s[x], cross(S[x],E[x])); y = -4j*flip*th/np.sqrt(3)
            W = W@(one+(np.sinh(y*np.sqrt(3)/4)/(np.sqrt(3)/4))*Xx+(np.cosh(y*np.sqrt(3)/4)-1)*(16/3.)*Xx@Xx)   # X^3 = 3/16 X
        return R,th,u,g,W
    def run(De,J,Jp,flip=1.):
        R,th,u,g,W = theorem2(De,J,Jp,flip)
        Am = W@Hel@W.getH()+sum(J*dot(s[x],S[x])+Jp*dot(s[x],E[x])+De*dot(S[x],E[x])+u*(num[x]-2*dbl[x]) for x in range(n))
        He0 = sum(h1[i,j]*(cf[i].getH()@cf[j]) for i in range(6) for j in range(6))
        nd = [cf[2*x].getH()@cf[2*x]+cf[2*x+1].getH()@cf[2*x+1] for x in range(n)]; dd = [cf[2*x].getH()@cf[2*x]@cf[2*x+1].getH()@cf[2*x+1] for x in range(n)]
        He0 = (He0+.8*sum(dd)+.5*nd[0]@nd[1]).toarray(); e, v = np.linalg.eigh(He0)
        sing = np.array([0,1,-1,0])/2**.5; om = np.kron(np.kron(sing,sing),sing)
        psi = W@np.kron(v[:,0],om); Et = e[0]-.75*De*n
        err = np.linalg.norm(Am@psi-Et*psi); Z = np.cos(th)**2
        ge = []                                     # moments <c_i^+ (A-E)^k c_j> for different sites against Z times the free ones
        for i,j in ((0,2),(1,4),(3,5),(2,5)):
            a, b = c[j]@psi, cf[j]@v[:,0]
            for k in range(4):
                ge.append(abs(np.vdot(c[i]@psi, a)-Z*np.vdot(cf[i]@v[:,0], b))); a, b = Am@a-Et*a, He0@b-e[0]*b
                a2, b2 = c[j].getH()@psi, cf[j].getH()@v[:,0]
        rest = 9.                                   # on-site remainder: orthogonal to the free part, energy >= g
        r = c[0]@psi-np.cos(th)*(W@np.kron(cf[0]@v[:,0],om)); nr = np.vdot(r,r).real
        rest = (np.vdot(r,Am@r).real/nr-Et) if nr > 1e-12 else 9.
        return err, max(ge), rest, g, Z, Am, Et, u, th, W
    for p in ((1.,1.7,0.),(1.,-2.4,0.),(.8,.6,-1.1),(1.,6.,0.)):
        err,ge,rest,g,Z,Am,Et,u,th,W = run(*p)
        w = eigsh(Am, k=2, which='SA', tol=1e-9, return_eigenvectors=False).min()
        say(err < 1e-10 and ge < 1e-9 and rest > g-1e-9 and abs(w-Et) < 1e-7, f"Theorem 2 at Delta,J,J'={p}: W(phi x Omega) is the ground state ({err:.0e},{abs(w-Et):.0e}); moments 0 to 3 between sites are Z = {Z:.4f} times the free ones ({ge:.0e}); on-site rest at mean energy {rest:.3f} >= g = {g:.3f}")
        peak()
    err,ge = run(1.,1.7,0.,flip=-1.)[:2]
    say(err < 1e-6, f"the same with the other sign of the angle: residual {err:.2f}", control=True)
    # formula for W c+ W+ (random angle), on site 0
    th = theorem2(1.,1.7,0.)[1]; W = theorem2(1.,1.7,0.)[4]; er = []; er2 = []
    for a in range(2):
        for sign in (1,0):
            rhs = c[a].getH()@((1+np.cos(th))/2*one+2/3.*(1-np.cos(th))*dot(S[0],E[0]))
            for b in range(2):
                nb = c[1-b].getH()@c[1-b]; sg = one-2*nb if sign else one
                for i in range(3):
                    rhs = rhs+pau[i][b,a]*c[b].getH()@((1-np.cos(th))/3*sg@(S[0][i]+E[0][i])-2j/np.sqrt(3)*np.sin(th)*cross(S[0],E[0])[i])
            (er if sign else er2).append(abs(W@c[a].getH()@W.getH()-rhs).max())
    say(max(er) < 1e-12, f"formula (6): error {max(er):.0e}")
    say(max(er2) < 1e-6, f"formula (6) without the factor 1-2n: error {max(er2):.2f}", control=True)
    # hexagon: six spins 1/2 and the pair S,E; cost of a triplet
    def many(k): return [sum(np.kron(np.kron(np.eye(2**j),p/2),np.eye(2**(k-1-j))) for j in range(k)) for p in pau]
    t1 = [np.array([[0,1,0],[1,0,1],[0,1,0]])/2**.5, np.array([[0,-1j,0],[1j,0,-1j],[0,1j,0]])/2**.5, np.diag([1,0,-1])]
    w = np.linalg.eigvalsh(sum(np.kron(a,b) for a,b in zip(many(6),t1)))
    say(abs(w[0]+4) < 1e-9 and abs(w[-1]-3) < 1e-9, f"hexagon: sum s_j . (S+E) on the triplet lies in [{w[0]:.3f},{w[-1]:.3f}]")
print("BAD", bad, "peak MB %.0f" % peak())
sys.exit(bad > 0)

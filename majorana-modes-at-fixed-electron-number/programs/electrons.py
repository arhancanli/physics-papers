"""electrons.py: tests of the exact map, of the exchange of two flux tubes and of the bare electron, with true fermion operators
at a fixed number of electrons.  Floating point, small systems; no part of a proof.  Needs numpy.

Graph: the complete graph on four cells, drawn on a sphere (four triangular faces, a closed surface), and a triangle with two orbitals per cell.
All phases are put on the electrons that move (no gauge is chosen for convenience): an electron that goes from w to v gets exp(i A_l)."""
import itertools, resource, sys
import numpy as np
rng = np.random.default_rng(20270102)
bad = []
def check(name, value, limit, above=False):
    ok = (value > limit) if above else (value < limit)
    if not ok: bad.append(name)
    print(f"  {'ok  ' if ok else 'BAD '} {name}: {value:.3g} ({'must be above' if above else 'must be below'} {limit:g})")

class Model:
    """cells 0..V-1, m site orbitals per cell, bonds (v,w) with one orbital at each end, singlets chosen at random."""
    def __init__(self, V, edges, faces, m):
        self.V, self.E, self.F, self.m = V, edges, faces, m
        self.orb = {}
        for v in range(V):
            for i in range(m): self.orb[('a', v, i)] = len(self.orb)
            for l, e in enumerate(edges):
                if v in e: self.orb[('b', l, v)] = len(self.orb)
        self.n = len(self.orb)
        perm = rng.permutation(2*self.n)                       # random order of the modes: signs are really tested
        self.mode = {(o, s): int(perm[2*o+s]) for o in range(self.n) for s in (0, 1)}
        self.om = [0]*self.n
        for (o, s), k in self.mode.items(): self.om[o] |= 1 << k
        self.cell = [[o for key, o in self.orb.items() if (key[1] if key[0] == 'a' else key[2]) == v] for v in range(V)]
        self.cmask = [sum(self.om[o] for o in c) for c in self.cell]
        self.sA = [dict() for _ in range(V)]
    # Fock space: dict {bit mask: amplitude}
    @staticmethod
    def cre(vec, k):
        b = 1 << k
        return {s | b: (-a if bin(s & (b-1)).count('1') & 1 else a) for s, a in vec.items() if not s & b}
    @staticmethod
    def ann(vec, k):
        b = 1 << k
        return {s ^ b: (-a if bin(s & (b-1)).count('1') & 1 else a) for s, a in vec.items() if s & b}
    def poly(self, v, A):
        """s_A as a list of (coefficient, creation operators from left to right); the local pattern is the same in all cells."""
        A = tuple(sorted(A)); T = self.sA[v]
        if A in T: return T[A]
        x = self.orb[('a', v, 0)]; k = len(A)
        if k == 0: st = {0: 1.0}
        elif k % 2 == 0:
            loc = np.random.default_rng(sum(1 << (o-x) for o in A))
            st = {}
            for _ in range(3):
                p = list(loc.permutation(A)); c = loc.normal(); vec = {0: c}
                for a, b in zip(p[::2], p[1::2]):
                    u = self.cre(self.cre(vec, self.mode[b, 1]), self.mode[a, 0]); w = self.cre(self.cre(vec, self.mode[b, 0]), self.mode[a, 1])
                    vec = dict(u)
                    for s, z in w.items(): vec[s] = vec.get(s, 0) - z
                for s, z in vec.items(): st[s] = st.get(s, 0) + z
            nn = np.sqrt(sum(z*z for z in st.values())); st = {s: z/nn for s, z in st.items() if abs(z) > 1e-14}
        elif x in A: st = self.cre(self.vac(v, tuple(o for o in A if o != x)), self.mode[x, 0])
        else: st = {s: z*np.sqrt(2) for s, z in self.ann(self.vac(v, A+(x,)), self.mode[x, 1]).items()}
        T[A] = [(z, [k for k in range(2*self.n) if s >> k & 1]) for s, z in st.items()]
        return T[A]
    def vac(self, v, A):
        out = {}
        for z, ks in self.poly(v, A):
            vec = {0: z}
            for k in reversed(ks): vec = self.cre(vec, k)
            for s, a in vec.items(): out[s] = out.get(s, 0) + a
        return out
    def Ev(self, v, A1, A0, vec):
        """E_v(A1, A0) = s_A1 Pi_v s_A0^* applied to vec"""
        mid = {}
        for z, ks in self.poly(v, A0):
            u = vec
            for k in ks: u = self.ann(u, k)
            for s, a in u.items():
                if not s & self.cmask[v]: mid[s] = mid.get(s, 0) + np.conj(z)*a
        out = {}
        for z, ks in self.poly(v, A1):
            u = mid
            for k in reversed(ks): u = self.cre(u, k)
            for s, a in u.items(): out[s] = out.get(s, 0) + z*a
        return out
    def good(self, Ne):
        """basis of the good space: (sigma, empty site orbitals), one electron on each bond"""
        V, E, m = self.V, self.E, self.m; Nh = m*V+len(E)-Ne; B = []
        for sig in itertools.product((0, 1), repeat=len(E)):
            for S in itertools.combinations([(v, i) for v in range(V) for i in range(m)], Nh):
                A = [tuple([self.orb[('a', v, i)] for i in range(m) if (v, i) not in S] + [self.orb[('b', l, v)] for l, e in enumerate(E) if e[sig[l]] == v]) for v in range(V)]
                vec = {0: 1.0}
                for v in reversed(range(V)):
                    new = {}
                    for z, ks in self.poly(v, A[v]):
                        u = vec
                        for k in reversed(ks): u = self.cre(u, k)
                        for s, a in u.items(): new[s] = new.get(s, 0) + z*a
                    vec = new
                B.append((sig, S, tuple(len(a) % 2 for a in A), [tuple(sorted(a)) for a in A], vec))
        return B
    def key(self, mask): return tuple(o for o in range(self.n) if mask & self.om[o])
    def matrix(self, B0, B1, op):
        """matrix of op (function of a basis entry, returns a vector) from span B0 to span B1, and the largest part outside B1"""
        idx = {tuple(sorted(o for a in b[3] for o in a)): j for j, b in enumerate(B1)}
        M = np.zeros((len(B1), len(B0)), complex); out = 0.0
        for j, b in enumerate(B0):
            vec = op(b); tot = sum(abs(a)**2 for a in vec.values()); amp = {}
            for s, a in vec.items():
                i = idx.get(self.key(s))
                if i is not None: amp[i] = amp.get(i, 0) + np.conj(B1[i][4].get(s, 0))*a
            for i, a in amp.items(): M[i, j] = a
            out = max(out, tot - sum(abs(a)**2 for a in amp.values()))
        return M, out

def flip(A, *o): return tuple(sorted(set(A) ^ set(o)))
def terms(M, B):
    """the building blocks without phases, split by the number dN of electrons that go from w to v over the bond l=(v,w)"""
    T, hop, pair, R = [], [], [], 0.0
    for l, (v, w) in enumerate(M.E):
        lv, lw = M.orb[('b', l, v)], M.orb[('b', l, w)]
        def turn(b, kind, dn):
            Av, Aw = b[3][v], b[3][w]; d = (1 if lv not in Av else -1)
            if kind == 'T':
                out = {}
                if d+1 != dn: return out
                for i in range(M.m):
                    for j in range(M.m):
                        x, y = M.orb[('a', v, i)], M.orb[('a', w, j)]
                        if x in Av or y not in Aw: continue
                        for s, a in M.Ev(v, flip(Av, x, lv), Av, M.Ev(w, flip(Aw, y, lw), Aw, b[4])).items(): out[s] = out.get(s, 0) + a
                return out
            want = {'hop': (1, 0), 'pair': (0, 0)}[kind]      # a*_(l,w) a_(l,v) needs v odd, w even; a*_(l,w) a*_(l,v) needs both even
            if (len(Av) % 2, len(Aw) % 2) != want or d != dn: return {}
            return M.Ev(w, flip(Aw, lw), Aw, M.Ev(v, flip(Av, lv), Av, b[4]))
        res = {}
        for kind, dns in (('T', (0, 2)), ('hop', (1, -1)), ('pair', (1, -1))):
            for dn in dns:
                X, o = M.matrix(B, B, lambda b: turn(b, kind, dn)); res[kind, dn] = X; R = max(R, o)
        T.append({d: res['T', d] for d in (0, 2)}); hop.append({d: res['hop', d] for d in (1, -1)}); pair.append({d: res['pair', d] for d in (1, -1)})
    return T, hop, pair, R
def assemble(M, B, tm, A, par, rT=None, rf=None):
    """the Hamiltonian of the good space in the vector potential A, every moving electron carries its phase"""
    T, hop, pair, _ = tm; t, mu, tau, dl = par; E = len(M.E); rT = np.ones(E) if rT is None else rT; rf = np.ones(E) if rf is None else rf
    H = np.diag([sum(mu[v]*(b[2][v]-.5) for v in range(M.V)) for b in B]).astype(complex)
    for l in range(E):
        X = -t[l]*rT[l]*sum(np.exp(1j*A[l]*d)*T[l][d] for d in T[l]) + rf[l]*sum(np.exp(1j*A[l]*d)*(tau[l]*hop[l][d]+dl[l]*pair[l][d]) for d in (1, -1))
        H += X + X.conj().T
    return H
def holes(M, Nh, t, u, A, r=None):
    C = list(itertools.combinations([(v, i) for v in range(M.V) for i in range(M.m)], Nh)); ix = {c: j for j, c in enumerate(C)}; H = np.zeros((len(C),)*2, complex)
    for l, (v, w) in enumerate(M.E):
        for c in C:
            for i in range(M.m):
                for j in range(M.m):
                    if (v, i) in c and (w, j) not in c:       # a hole goes from v to w, an electron from w to v
                        d = tuple(sorted((set(c)-{(v, i)}) | {(w, j)})); z = -t[l]*(1 if r is None else r[l])*u[l]*np.exp(1j*A[l])
                        H[ix[d], ix[c]] += z; H[ix[c], ix[d]] += np.conj(z)
    return H, C
def fermions(M, par, u, s=None):
    _, mu, tau, dl = par; V = M.V; n = 2**V; f = []
    for v in range(V):
        X = np.zeros((n, n))
        for c in range(n):
            if c >> v & 1: X[c ^ (1 << v), c] = (-1)**bin(c & ((1 << v)-1)).count('1')
        f.append(X)
    H = sum(mu[v]*(f[v].T@f[v]-.5*np.eye(n)) for v in range(V)).astype(complex)
    for l, (v, w) in enumerate(M.E):
        X = u[l]*(1 if s is None else s[l])*(tau[l]*f[w].T@f[v] + dl[l]*f[w].T@f[v].T); H += X + X.conj().T
    return H, f
def classes(M):
    """one representative for each class of Z2 fields"""
    seen, out = set(), []
    for u in itertools.product((1, -1), repeat=len(M.E)):
        orb = min(tuple(u[l]*g[v]*g[w] for l, (v, w) in enumerate(M.E)) for g in itertools.product((1, -1), repeat=M.V))
        if orb not in seen: seen.add(orb); out.append(np.array(u))
    return out
def params(M): return (.5+rng.random(len(M.E)), rng.normal(size=M.V), rng.normal(size=len(M.E))+1j*rng.normal(size=len(M.E)), rng.normal(size=len(M.E))+1j*rng.normal(size=len(M.E)))
def parity(V, p): return [c for c in range(2**V) if bin(c).count('1') % 2 == p]
def predicted(M, Ne, par, A, p, us=None):
    Nh = M.m*M.V+len(M.E)-Ne; L = []
    for u in (classes(M) if us is None else us):
        hb = np.linalg.eigvalsh(holes(M, Nh, par[0], u, A)[0]); q = parity(M.V, p); hf = np.linalg.eigvalsh(fermions(M, par, u)[0][np.ix_(q, q)])
        L += list((hb[:, None]+hf[None]).ravel())
    return np.sort(L)
def sector(M, B, A, u):
    """the vectors |S,Phi;u> in the gauge in which every electron carries its phase"""
    cols = {}
    for j, (sig, S, Phi, _, _) in enumerate(B):
        # W = exp(i sum A_l n_(l,v)), v the first end of l; sigma_l = 0 means: the electron sits at v
        cols.setdefault((S, Phi), np.zeros(len(B), complex))[j] = np.prod([(u[l] if sig[l] else 1)*(1 if sig[l] else np.exp(1j*A[l])) for l in range(len(M.E))])
    return cols
def frame(M, B, A, u, Nh, p):
    cols = sector(M, B, A, u); C = list(itertools.combinations([(v, i) for v in range(M.V) for i in range(M.m)], Nh)); q = parity(M.V, p)
    Q = np.array([cols[S, tuple(c >> v & 1 for v in range(M.V))] for S in C for c in q]).T
    return Q/np.linalg.norm(Q[:, 0]), C, q
def expm(H, dt): e, U = np.linalg.eigh(H); return (U*np.exp(-1j*dt*e))@U.conj().T

K4 = (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)])
def flux(M, x, prod=True):
    """value of a field of the bonds round each triangular face: a product of signs, or a sum of phases"""
    r = []
    for f in M.F:
        a, b, c = f; e = {e: l for l, e in enumerate(M.E)}
        r.append(x[e[a, b]]*x[e[b, c]]*x[e[a, c]] if prod else x[e[a, b]]+x[e[b, c]]-x[e[a, c]])
    return np.array(r)

print("1. Exact map on a closed surface: four cells, 32 spin modes, every N_e below; tubes in 0, 2 and 4 faces, random amplitudes")
M = Model(*K4, 1); keep = {}
two = np.array([0, 0, 0, 0, 0, np.pi]); four = np.array([np.pi, 0, 0, 0, 0, np.pi])
odd = [x for x in itertools.product((0, 1), repeat=6) if sum(int(round(z)) % 2 for z in flux(M, x, False)) % 2]
check("fields on the bonds with an ODD number of tubes h/2e (there is none on a closed surface)", len(odd), .5)
for Ne in (7, 8, 9):
    B = M.good(Ne); tm = terms(M, B); par = params(M); keep[Ne] = (B, tm, par); p = Ne % 2
    for name, A in (("no tube", np.zeros(6)), ("two tubes", two), ("four tubes", four), ("random field", 7*rng.random(6))):
        ev = np.linalg.eigvalsh(assemble(M, B, tm, A, par)); pr = predicted(M, Ne, par, A, p)
        if len(ev) != len(pr): bad.append("dimension")
        check(f"N_e={Ne}, {name}, {len(ev)} states: levels against holes + free fermions", np.abs(ev-pr).max(), 1e-10)
    check(f"N_e={Ne}: part of the terms outside the good space", tm[3], 1e-10)
    check(f"CONTROL N_e={Ne}: fermion parity opposite to N_e", np.abs(ev-predicted(M, Ne, par, A, 1-p)).max(), 1e-2, True)
par = keep[8][2]; z = np.zeros(6)
check("tubes h/e act like no tube (difference of all levels)", np.abs(np.linalg.eigvalsh(assemble(M, *keep[8][:2], 2*two, par))-np.linalg.eigvalsh(assemble(M, *keep[8][:2], z, par))).max(), 1e-10)
one = np.ones(6); uv = np.array([1, 1, 1, 1, 1, -1]); e0 = [np.linalg.eigvalsh(holes(M, 2, par[0], u, A)[0])[0] for u, A in ((one, z), (uv, two), (one, two), (uv, z))]
check("holes: tubes h/2e WITH visons cost nothing", abs(e0[1]-e0[0]), 1e-10)
check("CONTROL holes: tubes h/2e without visons cost energy", e0[2]-e0[0], 1e-2, True)
check("CONTROL holes: visons without tubes cost energy", e0[3]-e0[0], 1e-2, True)

print("2. A whole exchange of two tubes (three crossings) in real time, with the number of electrons fixed")
# tubes in faces 0 and 1; i: 0 -> 2 over bond (1,3); k: 1 -> 0 over (2,3); i: 2 -> 1 over (0,3). Enclosed cell: 3.
def exchange(Ne, leak=0.0):
    B, tm, par = keep[Ne]; Nh = 10-Ne; p = Ne % 2; A = two.copy(); u = uv.copy(); Q, C, q = frame(M, B, A, u, Nh, p)
    U = np.eye(len(B), dtype=complex); Ub = np.eye(len(C), dtype=complex); Uf = np.eye(16, dtype=complex); s = np.ones(6); flt = flux(M, np.exp(1j*A).real)
    for l in (4, 5, 2):
        for stage in (0, 1):
            path = [.8, .45, .1, 0.0] if stage == 0 else [0.0, .2, .6, 1.0]
            for r in path:
                dt = .3+.9*rng.random(); rT = np.ones(6); rf = np.ones(6); rT[l] = max(r, leak); rf[l] = r
                U = expm(assemble(M, B, tm, A, par, rT, rf), dt)@U
                s2 = s.copy(); s2[l] *= r; Uf = expm(fermions(M, par, u, s2)[0], dt)@Uf
                Ub = expm(holes(M, Nh, par[0], uv, two, rT)[0], dt)@Ub
            if stage == 0:                                   # the bond is off: the tube crosses; nothing is done to the electrons
                if leak:                                     # control: the hole term stays on while the flux changes
                    for a in np.linspace(0, np.pi, 6)[1:-1]: A2 = A.copy(); A2[l] += a; U = expm(assemble(M, B, tm, A2, par, rT, rf), .4)@U
                A[l] += np.pi; s[l] *= -1
    G = np.diag([(-1.)**len(b[3][3]) for b in B])            # (-1)^(all electrons in cell 3)
    X = Q.conj().T@G@U@Q; sg = np.diag([(-1.)**(c >> 3 & 1) for c in range(16)]); Y = np.kron(Ub, (sg@Uf)[np.ix_(q, q)]); ph = np.vdot(Y, X); ph /= abs(ph)
    return flt, flux(M, np.exp(1j*A).real), np.linalg.norm(Q.conj().T@Q-np.eye(Q.shape[1])), np.linalg.norm(X.conj().T@X-np.eye(len(X)), 2), np.linalg.norm(X-ph*Y, 2)
for Ne in (8, 9, 7):
    f0, f1, o, leave, dist = exchange(Ne)
    check(f"N_e={Ne}: tubes back in the same two faces (number of changes)", np.abs(f0-f1).sum(), 1e-9); check(f"N_e={Ne}: the motion stays in the sector", leave+o, 1e-9)
    check(f"N_e={Ne}: motion = (holes) x (fermions) up to one phase, all states", dist, 1e-9)
check("CONTROL: hole term at 1/2 while the tube crosses", exchange(8, .5)[4], 1e-2, True)

print("3. The bare electron at a site orbital, and the line at zero energy")
B8, B9 = keep[8][0], keep[9][0]; u = uv; A = two
def blocks(Ne0, Ne1, M=M, u=u, A=A):
    p0, p1 = Ne0 % 2, Ne1 % 2; n = M.m*M.V+len(M.E); return n-Ne0, n-Ne1, p0, p1
def bare(M, B0, B1, Nh0, Nh1, p0, p1, v, i, s, create, u, A):
    k = M.mode[M.orb[('a', v, i)], s]; X, _ = M.matrix(B0, B1, lambda b: (M.cre if create else M.ann)(b[4], k))
    Q0, C0, q0 = frame(M, B0, A, u, Nh0, p0); Q1, C1, q1 = frame(M, B1, A, u, Nh1, p1); Y = Q1.conj().T@X@Q0
    return Y, np.linalg.norm(X@Q0-Q1@Y), C0, C1, q0, q1
def product(M, C0, C1, q0, q1, v, i, create, f):
    b = np.zeros((len(C1), len(C0)))
    for a, c in enumerate(C0):
        d = tuple(sorted(set(c) ^ {(v, i)}))
        if d in C1 and ((v, i) in c) == create: b[C1.index(d), a] = 1
    return b, f[np.ix_(q1, q0)]
fs = fermions(M, keep[8][2], u)[1]; v = 2
def compare(Ne0, Ne1, s, create, f, fac):
    B0, B1 = keep[Ne0][0], keep[Ne1][0]; Y, leave, C0, C1, q0, q1 = bare(M, B0, B1, 10-Ne0, 10-Ne1, Ne0 % 2, Ne1 % 2, v, 0, s, create, u, A); b, g = product(M, C0, C1, q0, q1, v, 0, create, f)
    Z = np.kron(b, g); ph = np.vdot(Z, Y); return min(np.linalg.norm(Y-sg*fac*Z) for sg in (ph/abs(ph),)), leave
up, dn = 0, 1
for name, a in (("add an up electron = b f*", (8, 9, up, True, fs[v].T, 1)), ("remove an up electron = b* f", (9, 8, up, False, fs[v], 1)), ("remove a down electron = b* f*/sqrt2", (9, 8, dn, False, fs[v].T, 2**-.5))):
    d, leave = compare(*a); check(name, d, 1e-9); check("   other Z2 fluxes reached", leave, 1e-9)
check("CONTROL: remove a down electron = b* f*", compare(9, 8, dn, False, fs[v].T, 1)[0], .1, True)
def line(M, B0, B1, par, Nh0, p0, v, i, u, A):
    """weight of the transition (ground state of holes) x (lowest fermion state) -> (ground state of the holes) x (any fermion state), adding an up electron"""
    Y, _, C0, C1, q0, q1 = bare(M, B0, B1, Nh0, Nh0-1, p0, 1-p0, v, i, 0, True, u, A)
    g0 = np.linalg.eigh(holes(M, Nh0, par[0], u, A)[0])[1][:, 0]; g1 = np.linalg.eigh(holes(M, Nh0-1, par[0], u, A)[0])[1][:, 0]; hf, f = fermions(M, par, u); phi = np.linalg.eigh(hf[np.ix_(q0, q0)])[1][:, 0]
    w = Y@np.kron(g0, phi); w = g1.conj()@w.reshape(len(C1), len(q1)); nx0 = sum(abs(g0[a])**2 for a, c in enumerate(C0) if (v, i) in c); nx1 = sum(abs(g1[a])**2 for a, c in enumerate(C1) if (v, i) in c)
    return np.linalg.norm(w)**2, np.linalg.norm(f[v].T[np.ix_(q1, q0)]@phi)**2, nx0*(1-nx1)
w, mf, bound = line(M, B8, B9, keep[8][2], 2, 0, 2, 0, u, A)
print(f"  four cells: line {w:.4f}, mean field {mf:.4f}, ratio {w/mf:.4f}, bound {bound:.4f}"); check("ratio minus bound", w/mf-bound, 1e-12)
M3 = Model(3, [(0, 1), (0, 2), (1, 2)], [], 2); par3 = params(M3); B0, B1 = M3.good(7), M3.good(8); tm3 = terms(M3, B0)
ev = np.linalg.eigvalsh(assemble(M3, B0, tm3, np.array([0, 0, 1.1]), par3)); check("triangle, two orbitals per cell, N_e=7: levels", np.abs(ev-predicted(M3, 7, par3, np.array([0, 0, 1.1]), 1)).max(), 1e-10)
for i in (0, 1):
    w, mf, bound = line(M3, B0, B1, par3, 2, 1, 1, i, np.ones(3), np.zeros(3)); print(f"  triangle, orbital {i+1}: ratio {w/mf:.4f}, bound {bound:.4f}"); check(f"orbital {i+1}: ratio minus bound", w/mf-bound, 1e-12)
pk = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
print(f"peak memory {pk:.0f} MB"); print("ALL PASSED" if not bad else "FAILED: "+"; ".join(bad)); sys.exit(1 if bad else 0)

# Floating-point tests of the lemmas of the paper on small clusters by exact matrices (not part of the proof).
# T1: operator inequality of the energy lemma.  T2: double commutator identity (plain model).  T3: the steps of the overlap
# lemma, each error against its bound, ground state and Gibbs state.  T4: local inequality in the Gibbs state.
import numpy as np, sys, resource, functools
print = functools.partial(print, flush=True)
from math import sqrt, exp, log
rng = np.random.default_rng(3); bad = 0
def check(name, ratio):
    global bad
    ok = bool(ratio <= 1 + 1e-9); bad += (not ok); print('  %-52s value/bound = %.4f %s' % (name, ratio, '' if ok else 'VIOLATED')); return ok
class Cluster:
    def __init__(o, hop, V=None, Uo=0., light=False):   # V=None: plain model with k = projection on one electron; light: only what the energy lemma needs
        n = o.n = len(hop); o.hop = hop; o.glue = V is not None; g = 2 if o.glue else 1; o.dim = 4**n * g**n
        Z = np.diag([1., -1.]); a = np.array([[0., 1.], [0., 0.]]); nm = 2*n; o.c = []
        for k in range(nm):
            M = np.eye(1)
            for j in range(nm): M = np.kron(M, Z if j < k else a if j == k else np.eye(2))
            o.c.append(np.kron(M, np.eye(g**n)))
        c = lambda x, s: o.c[2*x+s]; o.cc = c; I = np.eye(o.dim); o.I = I
        o.N = [c(x,0).T@c(x,0)+c(x,1).T@c(x,1) for x in range(n)]
        o.M = [N@(2*I-N) for N in o.N]; o.E = [I-M for M in o.M]
        if o.glue:
            w = o.w = sqrt(1+V*V/4); o.Ga = w-1-Uo/2; ta = lambda x, m: np.kron(np.eye(4**n), np.kron(np.kron(np.eye(2**x), m), np.eye(2**(n-1-x))))
            sx = np.array([[0., 1.], [1., 0.]]); o.k = []
            for x in range(n):
                k = (V/2)*ta(x, Z)@(o.N[x]-I) - ta(x, sx) + (Uo/2)*(o.N[x]-I)@(o.N[x]-I); o.k.append(k + (w-Uo/2)*I)
            o.P = []
            for x in range(n):
                e, u = np.linalg.eigh(o.k[x]); o.P.append(u[:, abs(e) < 1e-9]@u[:, abs(e) < 1e-9].T)
        else: o.k = o.M; o.P = o.E; o.Ga = 1.; o.w = 1.
        o.G = [] if light else [o.E[x]-o.P[x] for x in range(n)]
        o.S = []
        for x in range(0 if light else n):
            b = o.P[x]@c(x,1)@c(x,0)@o.P[x]; f = o.w if o.glue else 1.; o.S.append(f*(b+b.T)/2)
        o.T = {(i,j): -hop[i][j]*sum(c(i,s).T@c(j,s)+c(j,s).T@c(i,s) for s in (0,1)) for i in range(n) for j in range(i) if hop[i][j]}
        o.K = sum(o.k); o.TT = sum(o.T.values())
        if light: o.c = o.cc = o.N = None; return
        H = o.K+o.TT; o.e, o.u = np.linalg.eigh(H); o.e0 = o.e[0]; o.e = o.e-o.e0; o.H = H-o.e0*I
    def f(o, fn): return (o.u*fn(o.e))@o.u.T
def energy_lemma(o, theta, tag, control=False):
    n = o.n; t = abs(np.array(o.hop)); nb = t > 0; Ga = o.Ga; d2 = (nb.astype(int)@nb.astype(int) > 0) | nb
    tau1 = t.sum(1).max(); cs = max([sum(t[i][j] for i in range(n) if nb[i][j] and nb[i][k] and i != k) for j in range(n) for k in range(n) if nb[j][k]]+[0])
    ep = cs+tau1**2/(theta*Ga); g0 = 1/(theta-ep/Ga); g1 = 1/(theta-(ep+tau1)/Ga)-g0; assert theta-(ep+tau1)/Ga > 0
    if control: g0, g1 = 1/theta, 0.
    A = theta*o.K+o.TT; sharp = 1. if o.glue else .5
    for (i,j), Tb in o.T.items():
        PP = o.P[i]@o.P[j]; MM = o.M[i]@o.M[j]
        if o.glue: e, u = np.linalg.eigh(o.k[i]+o.k[j]); inv = (u*np.where(e > 1e-9, 1/np.where(e > 1e-9, e, 1), 0))@u.T
        else: inv = .5*MM                                                    # k_i+k_j = 2 on two broken sites
        h = PP@Tb@MM@inv@MM@Tb@PP; EEr = o.E[i]@o.E[j]-PP; A = A-(MM@Tb@EEr+(MM@Tb@EEr).T)      # the part with excited even sites is bounded separately (E_3)
        err = g0*o.I
        for x, y in ((i,j),(j,i)):
            err = err+sharp*(g0+g1)*sum(o.M[z] for z in range(n) if nb[x][z] and z != y)
            crowd = o.I.copy()
            for z in range(n):
                if z not in (i,j) and d2[x][z]: crowd = crowd@o.E[z]
            err = err+sharp*g1*(o.I-crowd)
        if control: err = g0*o.I
        A = A+h@err
    m = np.linalg.eigvalsh(A)[0]; global bad; ok = (m < -1e-9) if control else (m > -1e-9); bad += (not ok)
    print('  %-44s c_*=%.3f tau_1=%.3f g0=%.3f g1=%.3f lowest eigenvalue %.2e %s' % (tag, cs, tau1, g0, g1, m, ('(control: negative, as it must be)' if control else '') if ok else 'VIOLATED'))
def dcomm(o):
    a = rng.normal(size=o.n); O = sum(x*S for x, S in zip(a, o.S)); w = 0
    for (i,j), T in o.T.items(): C = T@O-O@T; w = max(w, abs(O@C-C@O+(a[i]+a[j])**2/4*T).max())
    global bad; bad += w > 1e-10; print('  [O,[T_b,O]] = -(a_i+a_j)^2/4 T_b, largest deviation %.1e' % w)
def overlap(o, blk, oth, l, Th=None):
    m = len(blk); S = m/2; Ga = o.Ga; c = o.cc; t = abs(np.array(o.hop)); tau = max(sqrt((t[x]**2).sum()) for x in blk)
    if Th is None: r = o.u[:, o.e < 1e-9]; rh = r/sqrt(r.shape[1])                # ground vectors as columns
    else: z = np.exp(-o.e*Th); rh = o.u*np.sqrt(z/z.sum())
    nor = lambda Y: np.linalg.norm(Y@rh); Mm = [nor(M) for M in o.M]; q = max(Mm); p = q*q; pg = max(nor(G)**2 for G in o.G)
    q2 = max(nor(o.M[x]@o.M[y]) for x in blk for y in blk if x != y) if m > 1 else 0
    a = [sum(c(x,s) for x in blk) for s in (0,1)]; words = [(1,0,1,1),(1,1,1,0),(0,1,0,0),(0,0,0,1)]   # (creator?,spin) of i and j; signs +,-,+,-
    let = lambda cr, s, x=None: (a[s].T if cr else a[s]) if x is None else (c(x,s).T if cr else c(x,s)); eta = (1,-1,1,-1)
    if o.glue:
        w = o.w; c2 = (1+1/w)/2; s2 = 1-c2; rho = lambda s: c2*exp(-Ga*s)-s2*exp(-(Ga+2)*s)
    else: rho = lambda s: exp(-s)
    xs, ws = np.polynomial.legendre.leggauss(8); xs = (xs+1)*l/2; ws = ws*l/2; kap = 4*sum(v*rho(s)**2 for s, v in zip(xs, ws))
    I = lambda f: sum(v*f(s) for s, v in zip(xs, ws)); SB = sum(o.S[x] for x in blk); out = []
    Kk = {x: np.linalg.eigh(o.k[x]) for x in blk}
    for Bset, tag in ((blk, "B=B'"), (oth, "B!=B'")):
        O = sum(o.S[x] for x in Bset); SO = len(Bset)/2; sO = nor(O) if Th is None else SO; D = np.zeros(4)
        for s, v in zip(xs, ws):
            x = (l-s)/2; ex, es = o.f(lambda e: np.exp(-x*e)), o.f(lambda e: np.exp(-s*e)); g = np.zeros(5)
            R = rh if Th is None else (o.u*np.exp(-o.e*(Th-x-s))/np.exp(-o.e*Th).sum())@o.u.T
            R0 = rh if Th is None else (o.u*np.exp(-o.e*(Th-x))/np.exp(-o.e*Th).sum())@o.u.T
            Rf = rh if Th is None else rh@rh.T; Lf = rh if Th is None else o.I
            tr = lambda Y, R: np.sum(Lf*(Y@R)) if Th is None else np.trace(Y@R)
            Y = 0
            for et, (ci,si,cj,sj) in zip(eta, words):
                psi = et*let(ci,si); z = sum(let(cj,sj,y)@o.P[y] for y in blk)
                g[0] += tr(O@ex@psi@es@let(cj,sj), R); g[1] += tr(O@ex@psi@es@z, R)
                Y = Y+psi@sum((Kk[y][1]*np.exp(-s*Kk[y][0]))@Kk[y][1].T@let(cj,sj,y)@o.P[y] for y in blk)
            g[2] = tr(O@ex@Y, R0); g[3] = tr(O@Y, Rf); g[4] = 4*rho(s)*tr(O@SB, Rf)
            D += v*rho(s)*(g[:4]-g[1:])
        V = o.TT@O-O@o.TT; cT = nor(V)
        Ia = I(rho); Ib = I(lambda s: rho(s)*(1-exp(-Ga*s))/Ga); Ic = I(lambda s: rho(s)*exp(-Ga*s)*(l-s)/2); Id = I(lambda s: rho(s)*exp(-Ga*s))
        bd = [Ia*sqrt(2*m)*sO*(sqrt(m*(m+1)*p)+m*sqrt(2*pg)), Ib*sqrt(2*m)*sO*m*sqrt(2)*tau*(1+2*q), Ic*sqrt(m*(4*m+2*m*(m-1)*p))*cT,
              Id*(m*(m-1)/2*2*sqrt(2)*SO*q2+m*(m-1)*SO*(p+q2*sqrt(2*pg))+2*m*SO*sqrt(pg))]
        for nme, x, y in zip('abcd', D, bd): check('%s step (%s)%s' % (tag, nme, '+(e)' if nme == 'd' else ''), abs(x)/y if y else 0)
        print('      error e_BB\' = %.2e, sum of bounds %.2e' % (abs(D.sum())/kap, sum(bd)/kap))
        bcol = 0
        for b, T in o.T.items():
            k = sum(z in Bset for z in b); bcol += k*abs(o.hop[b[0]][b[1]])
        be2 = sum((sum(z in Bset for z in b)*abs(o.hop[b[0]][b[1]]))**2 for b in o.T); check('%s |[T,O_B]|' % tag, cT/(sqrt(be2)+(1+sqrt(1.5))*q*bcol))
    if Th is not None: red = 230.3/Th
    else: red = 0
    if red < 2*Ga:
        check('local inequality q', max(Mm[x] - 2*sqrt((t[x]**2).sum())/(Ga-red) for x in range(o.n)) + 1 if red < Ga else 0)
        check('local inequality q_2', max(nor(o.M[i]@o.M[j])/((2*t[i][j]+4*max(sqrt((t[x]**2).sum()) for x in (i,j))*q)/(2*Ga-red)) for (i,j) in o.T))
def lattice(blocks, tin, lam, sg, adj):
    n = sum(blocks); lab = [b for b, m in enumerate(blocks) for _ in range(m)]; h = np.zeros((n,n))
    for i in range(n):
        for j in range(i):
            if lab[i] == lab[j]: h[i,j] = h[j,i] = tin*sg[(i+j) % len(sg)]
            elif (lab[j], lab[i]) in adj: h[i,j] = h[j,i] = lam
    return h
if __name__ == '__main__':
    print('T1 energy lemma, plain model')
    for tag, bl, adj, s in (('path of 5 sites', [1]*5, {(0,1),(1,2),(2,3),(3,4)}, .06), ('block of 3 and 2 single sites', [1,3,1], {(0,1),(1,2)}, .03), ('blocks 2-1-2', [2,1,2], {(0,1),(1,2)}, .03), ('one block of 5', [5], set(), .02)):
        for f in (1, 1.8):
            o = None; o = Cluster(lattice(bl, 1.75*s*f, s*f, (1,-1,1,1,-1), adj), light=True); energy_lemma(o, 1., tag); 
        energy_lemma(o, .7, tag+', theta=.7')
        if bl != [1]*5: energy_lemma(o, 1., tag+' without corrections', True)
    o = None; print('T2'); dcomm(Cluster(lattice([1,2,1], .3, .2, (1,-1,1), {(0,1),(1,2)})))
    print('T1 energy lemma with localised electrons')
    for bl, adj in (([1,1,1], {(0,1),(1,2)}), ([1,2], {(0,1)})):
        o = Cluster(lattice(bl, .05, .03, (1,-1), adj), 3.5, .2); energy_lemma(o, 1., str(bl)); energy_lemma(o, .7, str(bl)+' theta=.7')
    for lam in (.05, .01, .002):
        o = Cluster(lattice([3,1], 1.75*lam, lam, (1,-1,1), {(0,1)})); print('T3 plain model, blocks of 3 and 1 sites, lambda=%g, ground state' % lam); overlap(o, [0,1,2], [3], 1.)
        o = Cluster(lattice([2,2], 1.75*lam, lam, (1,-1), {(0,1)})); print('T3 plain model, blocks of 2 and 2 sites, lambda=%g, ground state' % lam); overlap(o, [0,1], [2,3], 1.)
    o = Cluster(lattice([3,1], 1.75*.02, .02, (1,-1,1), {(0,1)}))
    for Th in (40., 400., 4000.): print('T3/T4 plain model, blocks of 3 and 1, lambda=.02, T=%g' % (1/Th)); overlap(o, [0,1,2], [3], 1., Th)
    for lam in (.02, .004):
        o = Cluster(lattice([2,1], 2*lam, lam, (1,-1), {(0,1)}), 3.5, .2); print('T3 with localised electrons, blocks of 2 and 1, lambda=%g' % lam); overlap(o, [0,1], [2], 1.4); 
    print('   Gibbs state T=1/3000'); overlap(o, [0,1], [2], 1.4, 3000.)
    print('RESULT tests %s, violations %d, max MB %d' % ('OK' if not bad else 'FAILED', bad, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit(1 if bad else 0)

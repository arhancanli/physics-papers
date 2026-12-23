# Floating-point test of the susceptibility bound (5.4), Appendix A (not part of the proof): exact X_q on small rings against
#   X_q <= kappa/E_q - a(q),  |a_BB'| <= sup := 2 l lambda^2 (4 m i)^2, so |a(q)| <= L sup. a(q) is not computed; tested is X_q <= kappa/E_q + sup.  E_q = 2(1-cos q),  m = number of sites of a block (letters a_s = sum_x c_xs of norm sqrt m).
# The bound holds for every real even block operator k that commutes with N, with the particle-hole image of k on odd blocks. Here
#   k = sum_x M_x - g (S_tot)^2 + field S3_tot + hopping in the block.  A ring of L=2 has two bonds between its two blocks.
# States: Gibbs state on all particle numbers; ground states with N = m L (projected case). Also tested: E(N) >= E(mL).
# Part 2 makes the test sharp. For small lambda, X_q must equal (lambda kappa)^2 times the static susceptibility chi_q of S^1 in the pseudospin magnet
# with J' = 2 lambda^2 (Jp in the output); this fixes the normalisation of X_q, also for letters of norm sqrt m. (5.4) then says chi_q <= 1/(J' E_q) (Dyson, Lieb, Simon).
# Part 3: on a ring of four spins S (ground state, staggered field) J' E_q chi_q grows towards 1 with S: a constant smaller by 14 per cent would be refuted.
import numpy as np, sys, resource, functools
from itertools import combinations
from math import exp, sqrt, cos, sin, pi
print = functools.partial(print, flush=True); bad = 0
class Spinless:                       # one spin species on n orbitals, by particle number
    def __init__(o, n):
        o.n = n; o.b = [[sum(1 << i for i in c) for c in combinations(range(n), k)] for k in range(n+1)]; o.ix = [{x: i for i, x in enumerate(l)} for l in o.b]
        o.cr = {}                     # creation operator of orbital i from k to k+1 particles
        for k in range(n):
            for i in range(n):
                A = np.zeros((len(o.b[k+1]), len(o.b[k])))
                for j, x in enumerate(o.b[k]):
                    if not x >> i & 1: A[o.ix[k+1][x | 1 << i], j] = (-1)**bin(x & ((1 << i)-1)).count('1')
                o.cr[i, k] = A
    def hop(o, i, j, k):              # c_i^* c_j on k particles
        d = len(o.b[k]); return o.cr[i, k-1]@o.cr[j, k-1].T if k else np.zeros((d, d))
class Ring:
    def __init__(o, L, m, lam, t=0., g=0., field=0., sg=(1, -1, 1)):
        n = L*m; F = Spinless(n); o.L, o.m, o.n, o.F, o.lam = L, m, n, F, lam; o.E = {}; o.V = {}
        for u in range(n+1):
            for d in range(n+1):
                du, dd = len(F.b[u]), len(F.b[d]); Iu, Id = np.eye(du), np.eye(dd); H = np.zeros((du*dd, du*dd))
                nu = np.array([[x >> i & 1 for i in range(n)] for x in F.b[u]]).reshape(du, n); nd = np.array([[x >> i & 1 for i in range(n)] for x in F.b[d]]).reshape(dd, n)
                nn = nu[:, None, :]+nd[None, :, :]; br = (nn == 1); s3 = (nn-1)/2*(~br); diag = br.sum(2).astype(float)
                for B in range(L):
                    e = (-1)**B; blk = range(B*m, B*m+m); z = s3[:, :, blk].sum(2); diag += e*field*z-g*(z*z+.5*(~br[:, :, blk]).sum(2))   # S^2 = S3^2+sum(S1^2+S2^2 on a site)+pair hopping
                    for x in blk:
                        for y in blk:
                            if x != y: H -= g*np.kron(F.hop(x, y, u), F.hop(x, y, d))                 # b_x^* b_y
                            if x < y and t:
                                h = F.hop(x, y, u); h = h+h.T; f = F.hop(x, y, d); f = f+f.T; H -= e*t*sg[(x+y) % 3]*(np.kron(h, Id)+np.kron(Iu, f))
                    B2 = (B+1) % L; s = (-1)**(L//2-1) if B == L-1 else 1
                    for x in blk:
                        for y in range(B2*m, B2*m+m):
                            h = F.hop(x, y, u); h = h+h.T; f = F.hop(x, y, d); f = f+f.T; H -= lam*s*(np.kron(h, Id)+np.kron(Iu, f))
                H[np.diag_indices(du*dd)] += diag.ravel(); o.E[u, d], o.V[u, d] = np.linalg.eigh(H)
        o.e0 = min(e[0] for e in o.E.values()); o.eN = [min(o.E[u, N-u][0] for u in range(max(0, N-n), min(n, N)+1)) for N in range(2*n+1)]
        for k in o.E: o.E[k] = o.E[k]-o.e0
    def raise_up(o, w, u, d):  A = sum(w[i]*o.F.cr[i, u] for i in range(o.n)); return o.V[u+1, d].T@np.kron(A, np.eye(len(o.F.b[d])))@o.V[u, d]
    def raise_dn(o, w, u, d):  A = sum(w[i]*o.F.cr[i, d] for i in range(o.n)); return (-1)**u*o.V[u, d+1].T@np.kron(np.eye(len(o.F.b[u])), A)@o.V[u, d]
    def word(o, phi, l, u, d):        # matrix of sum_B phi_B W_B from (u,d) to (u+1,d+1) in the eigenbasis; the lowering part is its transpose
        xs, ws = np.polynomial.legendre.leggauss(14); xs = (xs+1)*l/2; ws = ws*l/2; Ef, Ei = o.E[u+1, d+1], o.E[u, d]; W = 0
        for B in range(o.L):
            if abs(phi[B]) < 1e-14: continue
            w = [1. if i//o.m == B else 0. for i in range(o.n)]
            A1, B1 = o.raise_up(w, u, d+1), o.raise_dn(w, u, d); A2, B2 = o.raise_dn(w, u+1, d), o.raise_up(w, u, d)
            for s, v in zip(xs, ws):
                Y = (A1*np.exp(-s*o.E[u, d+1]))@B1-(A2*np.exp(-s*o.E[u+1, d]))@B2; x = (l-s)/2
                W = W+phi[B]*o.lam*v*exp(-s)*np.exp(-x*Ef)[:, None]*Y*np.exp(-x*Ei)
        return W
    def X(o, q, l, Th=None):
        L, n = o.L, o.n; tot = 0.
        for f in (cos, sin):
            phi = [f(q*B)/sqrt(L) for B in range(L)]
            if max(map(abs, phi)) < 1e-12: continue
            if Th is None:            # ground vectors with N = n = mL, averaged
                r = 0; s = 0.
                for u in range(n+1):
                    d = n-u; g0 = np.where(o.E[u, d] < 1e-11)[0]; r += len(g0)
                    if len(g0) == 0: continue
                    if u < n and d < n: W = o.word(phi, l, u, d)[:, g0]; s += 2*(W**2/np.maximum(o.E[u+1, d+1], 1e-14)[:, None]).sum()
                    if u > 0 and d > 0: W = o.word(phi, l, u-1, d-1)[g0, :]; s += 2*(W**2/np.maximum(o.E[u-1, d-1], 1e-14)[None, :]).sum()
                tot += s/r
            else:
                D = Th-2*l; Z = sum(np.exp(-Th*e).sum() for e in o.E.values()); s = 0.
                for u in range(n):
                    for d in range(n):
                        W = o.word(phi, l, u, d); a, b = o.E[u+1, d+1][:, None], o.E[u, d][None, :]; dl = np.where(abs(a-b) < 1e-9/D, 1e-9/D, abs(a-b)); s += 2*(W**2*np.exp(-D*np.minimum(a, b))*(-np.expm1(-D*dl))/dl).sum()
                tot += s/Z
        return tot
def magnet(L, bonds, spins, field, Th, blk=None, g=0.):
    """static susceptibility of sum_B phi_B S^1_B at q=2 pi j/L; spins: list of (block, S); bonds between blocks b=(B,B') with coupling J: -J(S1S1+S2S2-S3S3)"""
    dims = [int(2*S+1) for _, S in spins]; D = int(np.prod(dims)); ops = []
    for i, (B, S) in enumerate(spins):
        k = np.arange(S, -S-.1, -1); up_ = np.diag(np.sqrt(S*(S+1)-k[1:]*(k[1:]+1)), 1); one = [np.eye(d) for d in dims]
        f = lambda A: functools.reduce(np.kron, one[:i]+[A]+one[i+1:]); ops.append((f((up_+up_.T)/2), f((up_-up_.T)/2), f(np.diag(k))))           # S1, i S2, S3
    tot = [[sum(o[a] for o, (B, _) in zip(ops, spins) if B == C) for a in range(3)] for C in range(L)]
    H = sum((-1)**C*field*tot[C][2] for C in range(L)); H = H-g*sum(t[0]@t[0]-t[1]@t[1]+t[2]@t[2] for t in tot)
    for B, C, J in bonds: H = H-J*(tot[B][0]@tot[C][0]-tot[B][1]@tot[C][1]-tot[B][2]@tot[C][2])                                                  # (iS2)(iS2)=-S2S2
    e, u = np.linalg.eigh(H); e = e-e[0]; z = np.exp(-Th*e); out = {}
    for j in range(1, L//2+1):
        x = 0.
        for f in (cos, sin):
            A = u.T@sum(f(2*pi*j*C/L)/sqrt(L)*tot[C][0] for C in range(L))@u; dl = abs(e[:, None]-e[None, :]); m = np.minimum(e[:, None], e[None, :]); sm = dl*Th < 1e-7
            x += (A**2*np.exp(-Th*m)*np.where(sm, Th, -np.expm1(-Th*dl)/np.where(sm, 1, dl))).sum()/z.sum()
        out[j] = x
    return out
def big_spins(S, hh, L=4):
    """ground state of the ring of L spins S with J'=1 and staggered field: J' E_q chi_q for q=pi/2 and pi; sectors of fixed S3, sparse matrices"""
    import scipy.sparse as sp, scipy.sparse.linalg as sla
    d = int(2*S+1); w = np.sqrt(S*(S+1)-(np.arange(d-1)-S)*(np.arange(d-1)-S+1)); G = np.indices((d,)*L).reshape(L, -1); tot = G.sum(0); mid_ = L*(d-1)//2      # index a = S3+S; w[a]: a -> a+1
    pw = np.array([d**(L-1-i) for i in range(L)]); sec = {}
    for c in (mid_-1, mid_, mid_+1): I = np.where(tot == c)[0]; pos = -np.ones(d**L, int); pos[I] = np.arange(len(I)); sec[c] = (I, pos, G[:, I])
    def ham(c):
        I, pos, g = sec[c]; m = g-S; diag = sum((-1)**B*hh*m[B] for B in range(L))+sum(m[B]*m[(B+1) % L] for B in range(L)); H = sp.diags(diag).tocsr()
        for B in range(L):
            C = (B+1) % L
            for x, y in ((B, C), (C, B)):                      # -(1/2) S+_x S-_y
                ok = np.where((g[x] < d-1) & (g[y] > 0))[0]; v = -.5*w[g[x][ok]]*w[g[y][ok]-1]; H = H+sp.csr_matrix((v, (pos[I[ok]+pw[x]-pw[y]], ok)), shape=H.shape)
        return H
    e, u = sla.eigsh(ham(mid_), k=1, which='SA', tol=1e-12); e0, u0 = e[0], u[:, 0]; out = []
    for j in (1, L//2):
        x = 0.
        for f in (cos, sin):
            ph = [f(2*pi*j*B/L)/sqrt(L) for B in range(L)]
            if max(map(abs, ph)) < 1e-12: continue
            for c, sgn in ((mid_+1, 1), (mid_-1, -1)):
                I, pos, g = sec[mid_]; y = np.zeros(len(sec[c][0]))
                for B in range(L):
                    ok = np.where(g[B] < d-1)[0] if sgn > 0 else np.where(g[B] > 0)[0]; amp = w[g[B][ok]] if sgn > 0 else w[g[B][ok]-1]; np.add.at(y, sec[c][1][I[ok]+sgn*pw[B]], .5*ph[B]*amp*u0[ok])
                A = ham(c)-e0*sp.identity(len(y)); z, info = sla.cg(A, y, rtol=1e-10, maxiter=20000); assert info == 0; x += 2*(y@z)
        out.append(x*2*(1-cos(2*pi*j/L)))
    return out
def run(tag, o, l, Ths, spinhalf=None):
    global bad
    i = 1-exp(-l); kap = 2*(1-exp(-2*l)); sup = 2*l*o.lam**2*(4*o.m*i)**2; okN = min(o.eN) >= o.eN[o.n]-1e-12; bad += not okN
    for Th in Ths:
        for j in range(1, o.L//2+1):
            q = 2*pi*j/o.L; Eq = 2*(1-cos(q)); x = o.X(q, l, Th); lim = kap/Eq; ok = x <= lim+sup; bad += not ok; cmpr = ''
            if spinhalf and Th is not None:
                y = (o.lam*kap)**2*spinhalf(Th)[j]; good = abs(x/y-1) < 25*o.lam*o.m; bad += not good; cmpr = ' X_q/((lambda kappa)^2 chi_q)=%.5f%s' % (x/y, '' if good else ' DIFFERENT')
            print('  %-40s l=%-3g %-20s q=%.3f X_q=%.5f ratio to kappa/E_q %.4f, allowed 1+%.4f, E(N)>=E(mL) %s%s %s' % (tag, l, 'ground states N=mL' if Th is None else 'T=%.3g Jp' % (1/Th/(2*o.lam**2)), q, x, x/lim, sup/lim, okN, cmpr, '' if ok else 'VIOLATED'))
if __name__ == '__main__':
    J = lambda lam: 2*lam*lam
    print('Part 1 and 2: electrons')
    for lam in (.001, .05):
        for hh in (0., .5):
            o = Ring(4, 1, lam, field=hh*J(lam)); eff = lambda Th: magnet(4, [(B, (B+1) % 4, J(lam)) for B in range(4)], [(B, .5) for B in range(4)], hh*J(lam), Th)
            run('L=4 m=1 lambda=%g field=%gJp' % (lam, hh), o, 3. if hh else 1., [None, 1/(.1*J(lam)), 1/(.5*J(lam))], eff if lam < .01 else None)
    for m, lam, t, g, hh in ((2, .001, 0., .01, 2.), (2, .02, .035, 0., 0.), (3, .0005, 0., .01, 2.), (3, .01, .0175, 0., 0.)):
        o = Ring(2, m, lam, t=t, g=g, field=hh*J(lam))                # two bonds: amplitude 2 lambda, so coupling 4 J' of the magnet
        eff = lambda Th: magnet(2, [(0, 1, 4*J(lam))], [(B, .5) for B in range(2) for _ in range(m)], hh*J(lam), Th, g=g)
        run('L=2 m=%d lambda=%g t=%g field=%gJp' % (m, lam, t, hh), o, 1., [None, 1/(.5*J(lam))], eff if t == 0 else None)
    print('Part 3: ground state of a ring of four spins S: largest Jp E_q chi_q over four fields'); top = 0
    for S, fields in ((.5, (.2, .5, 1., 2.)), (1., (.2, .5, 1., 2.)), (2.5, (.2, .5, 1., 2.)), (10., (.3, .6, 1., 2.)), (20., (.3, .6, 1., 2.))):
        r = [max((big_spins(S, hh)[k], hh) for hh in fields) for k in (0, 1)]; bad += max(r)[0] > 1+1e-8; top = max(top, max(r)[0])
        print('  S=%-4g  q=pi/2: %.4f (field %g)   q=pi: %.4f (field %g)' % (S, *r[0], *r[1]))
    sharp = top > .86; bad += not sharp; print('largest value %.4f; a constant smaller by 14 per cent would be refuted: %s' % (top, sharp))
    print('RESULT ring test %s, max MB %d' % ('OK' if not bad else 'FAILED', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit(1 if bad else 0)

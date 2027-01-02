# The lattice model itself on rings of 8 to 12 links (floating point), typed from the definition of H_N only. The electric field is cut at |E| <= K;
# what is cut away is bounded: eigenvalue i of the full H_N lies between lambda_i(A - diag(w)/(D - top)) and lambda_i(A), A = truncated matrix, B = hops out of the cut, D = lowest possible energy outside,
# w = diagonal of B B^T, which is diagonal: a state outside that is one hop away has exactly one field beyond the cut, and only the hop back at this link leads inside.
import sys, math, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from sea import sea
ok = True
def need(n, c):
    global ok
    if not c: ok = False; print('FAIL', n)
def basis(N, K, bg, boson=0):                                                       # fields E_n = integer + bg, q_n = E_n - E_(n-1) in {0,1} (n even), {-1,0} (n odd)
    lev = [x+bg for x in range(-int(K)-2, int(K)+3) if abs(x+bg) <= K+1e-9]; top = boson if boson else 1
    st = [[e] for e in lev]                                                         # st starts with E_(N-1) = E_(-1)
    for n in range(N): st = [s+[s[-1]+q] for s in st for q in (range(0, top+1) if n % 2 == 0 else range(-top, 1)) if abs(s[-1]+q) <= K+1e-9]
    return np.array([s[1:] for s in st if abs(s[-1]-s[0]) < 1e-9])
def ring(N, a, g, m=1., K=2.5, bg=.5, nev=4, boson=0, shift=0.):
    sts = basis(N, K, bg, boson); ix = {tuple(np.rint(2*s).astype(int)): i for i, s in enumerate(sts)}; sg = np.array([(-1)**n for n in range(N)]); q = sts-np.roll(sts, 1, 1); dia = (g*g*a/2)*((sts+shift)**2).sum(1)+m*(q*sg).sum(1); rows, cols, vals = [], [], []; w = np.zeros(len(sts))
    for s, i in ix.items():
        s = np.array(s)
        for n in range(N):
            for dd in (2, -2):
                t = s.copy(); t[n] += dd; qq = np.array([(t[n]-t[n-1])//2*sg[n], (t[(n+1) % N]-t[n])//2*sg[(n+1) % N]]); q0 = np.array([(s[n]-s[n-1])//2*sg[n], (s[(n+1) % N]-s[n])//2*sg[(n+1) % N]])
                if qq.min() < 0 or qq.max() > (boson if boson else 1): continue
                amp = math.sqrt(max(qq[0], q0[0])*max(qq[1], q0[1])) if boson else 1.
                j = ix.get(tuple(t))
                if j is None: w[i] += (amp/(2*a))**2
                else: rows.append(j); cols.append(i); vals.append(-amp/(2*a))
    A = sp.csr_matrix((vals, (rows, cols)), shape=(len(sts),)*2)+sp.diags(dia); A = A.tocsr(); k = min(nev, len(sts)-2)
    ev, vec = sl.eigsh(A, k=k, which='SA', v0=np.ones(len(sts))) if len(sts) > 400 else (lambda z: (z[0][:k], z[1][:, :k]))(np.linalg.eigh(A.toarray())); o = np.argsort(ev); return ev[o], vec[:, o], A, sts, w
def outside(N, a, g, K, bg, Ef):                                                    # lowest energy of a state with one |E_n| >= K+1: H_f >= E_f, field energy of the flattest configuration
    return Ef+(g*g*a/2)*sum(max(abs(K+1)-math.ceil(min(j, N-j)/2), .5)**2 for j in range(N))
def Estar(N, a, g):
    D = [sea(N, a, f) for f in np.linspace(0, np.pi, 9)]; L = N*a; return max(s['Ef']+(g*g/2)*(s['V']+s['s0']) for s in D)+g*g*L/8, min(s['Ef']+(g*g/2)*(s['V']+s['s0']) for s in D)+g*g*L/8, min(s['Ef'] for s in D)
def delta(N, a, g):
    L = N*a; gL = g*g*L; D1 = 2-.46*gL; D2 = 4-.63*gL; return g**4*L/4*((1/16+(.25+math.sqrt(.0032))**2)/D1+4*(.0092+.067/L)/D2)+1e-6*g**4*L/4 if D1 > 0 else None
if __name__ == '__main__':
    print('1. Proposition 1: lowest levels (theta = pi) against E* and delta; cut = largest possible shift by the cut of the field'); K = 3.5
    for N, a, g in ((8, 1., .3), (10, 1., .3), (12, 1., .3), (10, 1., .5), (12, 1., .5), (10, .8, .4), (12, .6, .4), (12, .6, .6)):
        ev, ve, A, sts, w = ring(N, a, g, K=K); up_, lo_, Ef = Estar(N, a, g); d = delta(N, a, g); top = ev[2]+.1; D = outside(N, a, g, K, .5, Ef); need('room', D > top)
        low = np.sort(sl.eigsh((A-sp.diags(w)/(D-top)).tocsr(), k=3, which='SA')[0]); cut = max(ev[:3]-low); line = 'N %2d a %.1f g %.1f: E0-E* %.2e (>= -%.2e)  E1-E0 %.1e  E2-E* %.4f, g^2 L %.4f  cut %.0e' % (N, a, g, ev[0]-lo_, d, ev[1]-ev[0], ev[2]-lo_, g*g*N*a, cut)
        need('Proposition 1 at N=%d a=%g g=%g' % (N, a, g), ev[0]-cut >= lo_-d and ev[1] <= up_+1e-9+abs(up_-lo_))
        if N == 10: r = 5; J = -np.roll(sts, -r, 1); ix = {tuple(np.rint(2*s).astype(int)): i for i, s in enumerate(sts)}; pm = np.array([ix[tuple(np.rint(2*s).astype(int))] for s in J]); par = [float(ve[pm, i]@ve[:, i]) for i in (0, 1)]; line += '  half turn %+.3f %+.3f' % tuple(par); need('half turn', abs(par[0]-1) < 1e-6 and abs(par[1]+1) < 1e-6)
        print(' '+line, flush=True)
    print('2. one charge: E0(9) - (E0(8)+E0(10))/2 in units m'); F = {}
    for name, bg in (('theta = pi', .5), ('theta = 0', 0.)):
        for g in (.3, .2):
            e = []
            for N in (8, 9, 10):                                                     # odd ring in the variables F_n = (-1)^n E_n: F_n + F_(n-1) in {0,1} at every site
                if N % 2 == 0: e.append(ring(N, 1., g, K=2.5+bg-.5+(bg == 0)*.5, bg=bg)[0][0]); continue
                lev = [x+bg for x in range(-3, 4) if abs(x+bg) <= 3]; st = [[x] for x in lev]
                for n in range(N): st = [s+[c-s[-1]] for s in st for c in (0, 1) if abs(c-s[-1]) <= 3]
                st = [s[1:] for s in st if abs(s[-1]-s[0]) < 1e-9]; ix = {tuple(s): i for i, s in enumerate(st)}; H = np.zeros((len(st),)*2)
                for s, i in ix.items():
                    H[i, i] = g*g/2*sum(x*x for x in s)+2*sum(s)
                    for n in range(N):
                        t = list(s); t[n] += 1; j = ix.get(tuple(t))
                        if j is not None: H[i, j] -= .5; H[j, i] -= .5
                e.append(np.linalg.eigvalsh(H)[0])
            F[name, g] = e[1]-(e[0]+e[2])/2
        print(' %s: %.4f (g=.3) %.4f (g=.2)' % (name, F[name, .3], F[name, .2]))
    need('charge', all(.93 < F['theta = pi', g] < 1.01 for g in (.3, .2)) and all(abs(F['theta = 0', g]) < .02 for g in (.3, .2)))
    print('3. controls: sum of squared weights T(N,b), two levels = 1/2, one level = 1 (b = 10.5/(g^2 L), a = 1)'); T = {}
    def TT(N, a, g, b, **kw): ev = ring(N, a, g, nev=12, **kw)[0]; x = np.exp(-b*(ev-ev[0])); return (x*x).sum()/x.sum()**2
    for name, kw in (('theta = pi, m/g = 25', dict(g=.04)), ('theta = 0, m/g = 25', dict(g=.04, bg=0., K=3.)), ('theta = pi, mass -25 g', dict(g=.04, m=-1.)), ('theta = .9 pi, m/g = 25', dict(g=.04, shift=-.05))):
        g = kw.pop('g'); T[name] = [TT(N, 1., g, 10.5/(g*g*N), **kw) for N in (8, 10, 12)]; print(' %-26s N = 8, 10, 12: ' % name+' '.join('%.4f' % x for x in T[name]), flush=True)
    need('controls', all(abs(x-.5) < .01 for x in T['theta = pi, m/g = 25']) and min(min(T[k]) for k in T if k not in ('theta = pi, m/g = 25', 'theta = .9 pi, m/g = 25')) > .9 and min(T['theta = .9 pi, m/g = 25']) > .52)
    g = 5.; U = {}                                                                    # mass 1 = .2 g: one vacuum according to numerics (.3336 in the continuum, .28 for the bare mass at g a = .5)
    for mg in (0., .2, 1.5):
        U[mg] = [TT(N, .5/g, g, 2*.5*N/g, m=mg*g, K=2.5) for N in (6, 8, 10, 12)]; print(' theta = pi, m/g = %-3g, g a = .5, 1/temperature = 2 x length, N = 6, 8, 10, 12: ' % mg+' '.join('%.4f' % x for x in U[mg]), flush=True)
    need('light mass flows to one level, heavy mass to two', all(x < y for x, y in zip(U[0.], U[0.][1:])) and min(U[.2]) > .55 and all(x > y for x, y in zip(U[1.5], U[1.5][1:])) and U[1.5][-1] < .52)
    a = 1.04; g = .3; eb = ring(8, a, g, K=2.5, boson=3)[0][0]; ef = ring(8, a, g, K=2.5)[0][0]; lo_ = Estar(8, a, g)[1]; print('4. bosonic matter (occupation up to 3, Bose factors), N = 8, a = 1.04, g = .3: E0 - E* = %.4f, allowed -%.4f (fermions %.5f)' % (eb-lo_, delta(8, a, g), ef-lo_)); need('bosons must violate the bound', eb < lo_-10*delta(8, a, g))
    print('ALL OK' if ok else 'FAILED')

# Section 5.1 with both copies of a ring of 3 islands written out: ground state, total charge 0, charges cut off, random C, J, q.
# A state is an array v[n_0,n_1,n_2,n'_0,n'_1,n'_2]; islands of copy 1 are the axes 0..2, of copy 2 the axes 3..5.  Nothing larger than such arrays is stored.
# usage: two_copies.py twist [control]     control: weights w_u(b) that are not of the form (5.1)
#        two_copies.py phases K            Lemma 3.1 with finite phases, sample number K
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arrays import np, lowest
twist, control = sys.argv[1] == 'twist', sys.argv[-1] == 'control'; cut = 3 if twist else 2; m = 2*cut+1; bd = [(0, 1), (1, 2), (2, 0)]
C = np.array([2.5, 3., 2.8]); q = np.array([.25, -.3, .4]); J = np.array([1., 1.5, 1.2]); h = J/2
n = np.indices((m,)*6)-cut; inside = n.sum(0) == 0; D = np.where(inside, sum(C[i % 3]*(n[i]-q[i % 3])**2 for i in range(6)), 1e3)      # D matters only where the total charge is 0
def hop(v, i, j):                               # exp(i(theta_i - theta_j)) v
    out = np.zeros_like(v); a, b = [slice(None)]*6, [slice(None)]*6; a[i], a[j], b[i], b[j] = slice(1, None), slice(None, -1), slice(None, -1), slice(1, None); out[tuple(a)] = v[tuple(b)]; return out
def E(k, v, s): x, y = bd[k]; return hop(v, x, y)+hop(v, x+3, y+3)+s*(hop(v, y, x)+hop(v, y+3, x+3))       # E1+E2 +- adjoint
def X(k, v, s): x, y = bd[k]; return hop(v, x, y+3)+hop(v, x+3, y)+s*(hop(v, y+3, x)+hop(v, y, x+3))       # hops between the copies
dot = lambda a, b: float(np.sum(a*b)); H = lambda v: D*v-sum(h[k]*E(k, v, 1) for k in range(3)); flat = lambda op: lambda v: op(v.reshape(D.shape)).ravel()
e0, f = lowest(flat(H), D.ravel(), np.where(inside, np.exp(-(n**2).sum(0)), 0.).ravel(), 1e-10); f = f.reshape(D.shape)
g = np.array([[1. if x == y else dot(f, hop(f, x, y)) for y in range(3)] for x in range(3)]); sig = g.min(0); gam = sig**2/np.sum(sig**2)
W = [np.array([1., .15, .05]) if control else gam/(g[x]*g[y]) for x, y in bd]
Om = lambda k, v: sum(W[k][u]*(hop(v, u, u+3)+hop(v, u+3, u)) for u in range(3))                           # sum of w_u 2 cos omega_u
if twist:
    def solve(b):                               # (H - e0)^(-1) on the complement of f, conjugate gradients
        P = lambda v: v-dot(f, v)*f; b = P(b); x = np.zeros_like(b); r = b.copy(); p = r.copy(); rr = dot(r, r); tol = 1e-20*rr
        for _ in range(3000):
            if rr <= tol: return x
            y = P(H(p)-e0*p); a = rr/dot(p, y); x += a*p; r -= a*y; r1 = dot(r, r); p = r+r1/rr*p; rr = r1
        raise SystemExit('FAILED no convergence')
    # K_s f and K_t f are -i times real vectors, so the phases cancel in R(A,B) = 2 <A f, (H - e0)^(-1) B f>
    kt = sum((Om(k, X(k, f, -1))+X(k, Om(k, f), -1))/2 for k in range(3)); st = solve(kt); mtt = sum(dot(Om(k, f), E(k, Om(k, f), 1))/h[k] for k in range(3)); up = sum(4/h[k]*2*(W[k]@(g*g)@W[k]) for k in range(3)); bad = False
    for a in (1., .4):
        ks = sum(h[k]*a*E(k, f, -1) for k in range(3)); mss = sum(h[k]*a*a*dot(f, E(k, f, 1)) for k in range(3)); mst = sum(a*dot(Om(k, f), X(k, f, 1)) for k in range(3))
        resp = 2*dot(ks, st); ss, stt, tt = mss-2*dot(ks, solve(ks)), mst-resp, mtt-2*dot(kt, st)
        print('twist a = %.1f, c = 1: <K_st> = %.3f (4 sum a c = %.3f)  response term %.3f  Phi_ss %.3f  Phi_st %.3f  Phi_tt %.3f <= %.3f  Phi_st^2/(Phi_ss Phi_tt) = %.3f' % (a, mst, 12*a, resp+0., ss, stt, tt, up, stt**2/ss/tt))
        bad |= abs(mst-12*a) > .01 or abs(resp) > 2e-3 or stt**2 > ss*tt or tt > up*(1+1e-3)
    if control: print('REFUSED the response term does not vanish' if bad else 'RESULT control not refused'); sys.exit(1 if bad else 0)
else:                                           # phases (s + t w_u(b) 2 cos omega_u / (2 h_b)) for the hops of the first kind and the opposite ones for the second kind
    K = int(sys.argv[2]); s, t = np.random.default_rng([3, K]).normal(size=2)*[1.2, .8]; R = np.eye(m, k=-1); c = np.kron(R, R.T)+np.kron(R.T, R); l, U = np.linalg.eigh(c)
    loc = [[(U*np.exp(.5j*t/h[k]*W[k][u]*l))@U.T for u in range(3)] for k in range(3)]
    def ph(k, v, conj):
        for u in range(3): A = loc[k][u].conj() if conj else loc[k][u]; v = np.moveaxis(np.tensordot(A.reshape((m,)*4), v, ((2, 3), (u, u+3))), (0, 1), (u, u+3))
        return v
    def hop2(k, v, s): x, y = bd[k]; return (hop(v, x, y)+hop(v, x+3, y+3)+s*(hop(v, x, y+3)+hop(v, x+3, y)))/2               # P (s=1), M (s=-1)
    def adj2(k, v, s): x, y = bd[k]; return (hop(v, y, x)+hop(v, y+3, x+3)+s*(hop(v, y+3, x)+hop(v, y, x+3)))/2
    def Hph(v):
        out = D*v; z = np.exp(1j*s)
        for k in range(3): a, b = ph(k, v, False), ph(k, v, True); out = out-h[k]*(ph(k, z*hop2(k, a, 1)+z.conjugate()*adj2(k, a, -1), False)+ph(k, z*hop2(k, b, -1)+z.conjugate()*adj2(k, b, 1), True))
        return out
    x, y = (np.random.default_rng(k).normal(size=D.shape)*inside for k in (1, 2)); herm = abs(np.vdot(x, Hph(y.astype(complex)))-np.conj(np.vdot(y, Hph(x.astype(complex)))))
    e1 = lowest(flat(Hph), D.ravel(), f.ravel().astype(complex))[0]; bad = e1-e0 < -1e-9 or herm > 1e-9
    print('finite phases s = %.3f, t = %.3f: change of the lowest energy %.3f (must be >= 0)' % (s, t, e1-e0))
print('RESULT no violation of a claim' if not bad else 'FAILED'); sys.exit(1 if bad else 0)

# Numerical renormalisation, program one: no symmetry is used, the bath is discretised with closed formulas.
# Floating point, truncated: an illustration, no part of any proof.
# usage: python3 -I blocks_one.py [states kept = 64] [ratio of the energy grid = 4]
# Output for each J: r = ||P S^z P|| / lambda in the span of the states of energy <= lambda = 2 t_N at step N (t_N: hopping of the
# discretised chain). J > 0: r tends to a constant. Controls J = 0 and J = -1: the norm itself does not go to zero.
# Then m(b)/b: ground-state magnetisation of the impurity in a field b on the impurity alone, divided by b.
import sys, math, resource
import numpy as np
KEEP = int(sys.argv[1]) if len(sys.argv) > 1 else 64
LAM = float(sys.argv[2]) if len(sys.argv) > 2 else 4.
STEPS = 26
LIMIT = 95                                      # MB; the program stops itself above
def memory():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m/1e6 if sys.platform == 'darwin' else m/1e3
def guard():
    if memory() > LIMIT: print("STOP memory"); print("RESULT FAIL"); sys.exit(1)
def interval(kind, a, b):                       # mass and mean energy of (a, b), 0 <= a < b <= 2
    if b < 1e-3:                                # the density is constant there up to 1e-7
        rho = 1/math.pi if kind == 'half' else 1/(2*math.pi)
        return rho*(b-a), .5*(a+b)
    s = lambda e: math.sqrt(max(0., 4-e*e))
    if kind == 'half':
        w = ((b*s(b)-a*s(a))/2+2*(math.asin(b/2)-math.asin(a/2)))/(2*math.pi); f = (s(a)**3-s(b)**3)/(6*math.pi)
    else:
        w = (math.asin(b/2)-math.asin(a/2))/math.pi; f = (s(a)-s(b))/math.pi
    return w, f/w
def chain(kind):
    ed = [2*LAM**(-k) for k in range(32)]+[0.]
    E, W = [], []
    for b, a in zip(ed[:-1], ed[1:]):
        w, e = interval(kind, a, b); E.append(e); W.append(w)
    E = np.array(E+[-e for e in E]); W = np.array(W+W)
    v = np.sqrt(W); v /= np.linalg.norm(v); Q = [v]; t = []
    for n in range(STEPS):
        x = E*Q[-1]
        for _ in range(3):
            for q in Q: x = x-q*(q@x)
        t.append(np.linalg.norm(x)); Q.append(x/t[-1])
    return t
cu = np.zeros((4, 4)); cd = np.zeros((4, 4)); cu[0, 1] = cu[2, 3] = 1; cd[0, 2] = 1; cd[1, 3] = -1   # site states: 0, up, down, both
PAR = np.diag([1., -1, -1, 1]); I4 = np.eye(4); I2 = np.eye(2)
def run(J, t, b=0.):
    Sz = np.diag([.5, -.5]); Sp = np.array([[0, 1.], [0, 0]]); sz = .5*(cu.T@cu-cd.T@cd); sp = cu.T@cd
    H = J*(np.kron(Sz, sz)+.5*(np.kron(Sp, sp.T)+np.kron(Sp.T, sp)))-b*np.kron(Sz, I4)
    S = np.kron(Sz, I4); Pi = np.kron(I2, PAR); A = [np.kron(I2, c) for c in (cu, cd)]; out = []
    for n in range(STEPS):
        e, U = np.linalg.eigh(H); e = e-e[0]; k = min(KEEP, len(e))
        while k < len(e) and k < KEEP+24 and e[k]-e[k-1] < 1e-3*t[n]: k += 1     # do not cut a multiplet
        e = e[:k]; U = U[:, :k]; S = U.T@S@U; Pi = U.T@Pi@U; A = [U.T@a@U for a in A]
        m = e <= 2*t[n]; g = e < 1e-7*t[n]
        out.append((t[n], np.linalg.norm(S[np.ix_(m, m)], 2), float(np.trace(S[np.ix_(g, g)])/g.sum())))
        H = np.kron(np.diag(e), I4)
        for a, c in zip(A, (cu, cd)):
            x = np.kron(a.T@Pi, c); H -= t[n]*(x+x.T)
        A = [np.kron(Pi, c) for c in (cu, cd)]; S = np.kron(S, I4); Pi = np.kron(Pi, PAR); guard()
    return out
ok = True
for kind, JS in (('half', (3., 2., 1.4, 1., .7)), ('line', (3., 2., 1.4))):
    t = chain(kind); ok &= abs(t[-1]/t[-2]*LAM**.5-1) < 1e-3
    for J in JS:
        r = [x[1]/(2*x[0]) for x in run(J, t)][-4:]      # even and odd steps alternate: compare steps of equal parity
        ok &= abs(r[3]/r[1]-1) < .02 and abs(r[2]/r[0]-1) < .02
        print("BLOCK %s J %.2f r %.4g (last four steps %s)" % (kind, J, max(r[2:]), " ".join("%.4g" % x for x in r)), flush=True)
    for J in (0., -1.):
        o = run(J, t); ok &= o[-1][1] > .4
        print("CONTROL %s J %.2f norm at steps 5, 11, 18, 25: %s" % (kind, J, " ".join("%.4f" % o[i][1] for i in (5, 11, 18, 25))), flush=True)
t = chain('half')
for J in (2., 1., .7, -1.):
    m = [run(J, t, b)[-1][2]/b for b in (1e-2, 1e-3, 1e-4)]
    print("FIELD half J %.2f m(b)/b for b = 1e-2, 1e-3, 1e-4: %s" % (J, " ".join("%.4g" % x for x in m)), flush=True)
    ok &= (m[2] < 1.1*m[1]) if J > 0 else m[2] > 4000
print("memory MB %.0f" % memory()); print("RESULT", "OK" if ok else "FAIL"); sys.exit(0 if ok else 1)

# Canonical sums Z_N on the 4x4 torus as traces Tr T^4 of the SIGNED slice operator (slice.h), which is built from the Grassmann integral of one
# time slice and knows nothing about loops. Compared with the loop sums of loops_4x4.cpp.
# usage: transfer_matrix.py LIBRARY LOG...            logs of loops_4x4
#        transfer_matrix.py LIBRARY LOG... wrong      control: staggered sign of the time links left out; the numbers must disagree
import ctypes, numpy as np, sys, re
wrong = sys.argv[-1] == 'wrong'; logs = sys.argv[2:-1] if wrong else sys.argv[2:]
L = ctypes.CDLL(sys.argv[1]); D = np.ctypeslib.ndpointer(float, flags='C'); I = np.ctypeslib.ndpointer(np.int32, flags='C'); J = np.ctypeslib.ndpointer(np.int64, flags='C')
L.setup.argtypes = [ctypes.c_int, ctypes.c_int, I, I, D, D, ctypes.c_double, ctypes.c_double]; L.act.argtypes = [ctypes.c_long, J, D, D]
def act(ix, v):
    o = np.empty(len(ix)); L.act(len(ix), ix, np.ascontiguousarray(v, float), o); return o
c = np.arange(6**4); q = np.zeros(6**4, int); ix = np.zeros(6**4, np.int64)
for s in range(4): d = c // 6**s % 6; q += (d == 4) * 1 - (d == 5) * 1; ix += d.astype(np.int64) * 7**s
S = [ix[q == N].copy() for N in range(5)]; worst = 0
for name in logs:
    t = open(name).read(); M = float(re.search(r'M = (\S+):', t).group(1)); ref = [float(x) for x in re.search(r'Z_N, N=0..4: (.*)', t).group(1).split()]; Z0 = float(re.search(r'Z\(0\) = (\S+)', t).group(1))
    n = M**3 if M > 1 else 1.; eta0 = np.array([1. if wrong else (-1.)**x for x in range(4)])
    L.setup(4, 4, np.arange(4, dtype=np.int32), np.array([1, 2, 3, 0], np.int32), np.array([1., 1., 1., -1.]), eta0, M, n); r = []
    for N in range(5): T = np.array([act(S[N], e) for e in np.eye(len(S[N]))]).T; T2 = T @ T; r.append(np.trace(T2 @ T2) * n**16)
    dev = [a / b - 1 for a, b in zip(r, ref)] + [(r[0] + 2 * sum(r[1:])) / Z0 - 1]; worst = max(worst, max(map(abs, dev)))
    print('M = %g: relative differences for N = 0..4 and for Z(0): ' % M + ' '.join('%.1e' % x for x in dev))
if wrong: print('RESULT wrong signs ' + ('refuted' if worst > 1e-6 else 'NOT refuted') + ', largest difference %.1e' % worst); sys.exit(int(worst <= 1e-6))
print('RESULT transfer matrix ' + ('PASS' if worst < 1e-9 else 'FAIL') + ', largest difference %.1e' % worst); sys.exit(int(worst >= 1e-9))

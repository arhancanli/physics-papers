"""Test of the two chains against each other on a small family that is wrong on purpose (few modes, x1 times 0.7): both must give nearly the same bounds.

usage: python test_small_family.py make family.bin small.bin
       python test_small_family.py compare small.json LOG0,LOG1,LOG2,LOG3,LOG4     small.json from chain2_defects.py, LOGn from chain1_defects"""
import sys, json, numpy as np
if sys.argv[1] == 'make':
    f, g = open(sys.argv[2], 'rb'), open(sys.argv[3], 'wb')
    rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
    wr = lambda L: g.write(b''.join(int(v).to_bytes(16, 'little', signed=True) for v in L))
    small, box, n = (5, 3, 2), [], []
    for d in range(4):
        q = rd(4)
        box.append(q[:3])
        n.append(q[3])
        wr(list(small) + [q[3]])
        wr(rd(4 * q[3]))
    wr(rd(4 * sum(n) + 4))
    for d in range(4):
        sh = [2 * b + 1 for b in box[d]]
        cut = tuple(slice(b - m, b + m + 1) for b, m in zip(box[d], small))
        for i in range(n[d] * 4):
            r = np.frombuffer(f.read(16 * int(np.prod(sh))), np.uint64).reshape(sh + [2])[cut].reshape(-1, 2)
            v = [(h << 64) + l for h, l in zip(r[:, 1].astype(np.int64).tolist(), r[:, 0].tolist())]
            wr([x * 7 // 10 if i % 4 == 0 else x for x in v])
    print('RESULT small family written')
    sys.exit()
J = json.load(open(sys.argv[2]))
R, mon, unit, w = J['R'], [[tuple(a) for a in M] for M in J['mons']], 2.0**-J['B'], {}
def add(name, a, b):
    x = w.setdefault(name, [0., 0., 9e9, 0.])
    w[name] = [max(x[0], a), max(x[1], b), min(x[2], b / a), max(x[3], b / a)]
for n, name in enumerate(sys.argv[3].split(',')):
    for line in open(name):
        t = line.split()
        if t and t[0] == 'E' and int(t[1]) == n:
            i = mon[n].index(tuple(map(int, t[2:6])))
            for c in range(4):
                a, b = float.fromhex(t[6 + c]) * 2.0**(15 * n), R['E%d' % n][i][c] * unit
                if n or c != 1: add('C%d %s' % (n, ('x1', 'x2', 'u1', 'u2')[c]), a, b)
        elif n == 4 and t and t[0] == 'C4' and len(t) == 7 and t[1] in '0123':
            add('C4 row %d' % (int(t[1]) + 1), float.fromhex(t[6]) * 2.0**60, R['C4'][int(t[1])][mon[4].index(tuple(map(int, t[2:6])))] * unit)
good = len(w) >= 21
for name, x in w.items():
    good = good and .95 < x[2] and x[3] < 1.1
    print('%-9s largest bound chain 1 %.4e, chain 2 %.4e ; ratio of the single bounds between %.4f and %.4f' % (name, *x))
print('RESULT small family', 'OK' if good else 'DIFFERENT')

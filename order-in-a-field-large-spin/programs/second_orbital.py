# second_orbital.py: exact second-order effective Hamiltonian of the model with a second orbital (Section 10), rational arithmetic.
# Graphs: one bond, chain of three sites, triangle; it also evaluates the one-orbital case W = 0 (coupling D = 1) and the energies on one site.
# usage: python3 -I second_orbital.py [control]     control: a wrong formula for D must be refuted
import sys, itertools
from fractions import Fraction as F
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
def onsite(o, U, Dl, W):                                   # o = (p up, p down, e up, e down); energy + (U/2) * number
    p = o[0]+o[1]; e = o[2]+o[3]; return -U*o[0]*o[1]+Dl*e-W*e*p+U/2*(p+e)
def second_order(n, edges, U, Dl, W, t, te):
    mode = lambda x, o, s: 4*x+2*o+s; hops = []
    for x, y in edges:
        for s in (0, 1):
            for a, b in ((x, y), (y, x)): hops += [(mode(a, 0, s), mode(b, 0, s), -t), (mode(a, 0, s), mode(b, 1, s), -te), (mode(b, 1, s), mode(a, 0, s), -te)]
    def V(v):
        r = {}
        for st, c in v.items():
            for a, b, h in hops:                           # c*_a c_b
                if not st >> b & 1: continue
                s1 = st ^ (1 << b)
                if s1 >> a & 1: continue
                sg = (-1)**(bin(st & ((1 << b)-1)).count('1')+bin(s1 & ((1 << a)-1)).count('1')); s2 = s1 | 1 << a; r[s2] = r.get(s2, 0)+sg*h*c
        return r
    en = lambda st: sum(onsite([st >> (4*x+i) & 1 for i in range(4)], U, Dl, W) for x in range(n))
    low = [sum(3 << (4*x) for x in range(n) if occ[x]) for occ in itertools.product((0, 1), repeat=n)]; out = {}
    for st in low:
        w = {k: -c/en(k) for k, c in V({st: F(1)}).items() if c}
        for k, c in V(w).items():
            if c and k in low: out[(k, st)] = c
    return low, out
U = F(1); wrong = 0; total = 0
for n, edges in ((2, [(0, 1)]), (3, [(0, 1), (1, 2)]), (3, [(0, 1), (1, 2), (0, 2)])):
    for Dl, W, t, te in ((U, F(2, 3), F(1), F(1)), (U, F(0), F(1), F(1)), (U, F(0), F(1), F(0)), (U, F(3, 5), F(1), F(1)), (U, F(7, 10), F(1), F(1)), (F(4, 3), F(1, 2), F(1), F(3, 2)), (U, F(2, 3), F(-1), F(1))):
        low, o = second_order(n, edges, U, Dl, W, t, te); j = 2*t*t/U; A1 = 2*te*te/(U+Dl)
        D = 1-(te/t)**2*U*(1/(U+Dl-2*W)-1/(U+Dl))
        if CONTROL: D = 1-(te/t)**2*U*(1/(U+Dl-W)-1/(U+Dl))
        for s in low:
            occ = [s >> (4*x) & 1 for x in range(n)]; d = sum(-(j+A1)*(occ[x]+occ[y])+2*D*j*occ[x]*occ[y] for x, y in edges); total += 1; wrong += o.get((s, s), 0) != d
            for s2 in low:
                if s2 != s:
                    ex = sum(-j for x, y in edges if occ[x] != occ[y] and s2 == s ^ (3 << 4*x) ^ (3 << 4*y)); total += 1; wrong += o.get((s2, s), 0) != ex
        if n == 2: print('t_e/t =', te/t, ' Delta/U =', Dl, ' W/U =', W, ' ->  D =', D)
for w in (F(0), F(1, 2), F(2, 3), F(74, 100)):
    e = sorted(onsite(o, U, U, w) for o in itertools.product((0, 1), repeat=4)); ok = e[0] == e[1] == 0 and e[2] >= min(U/2, 3*U/2-2*w); wrong += not ok
    print('one site, W/U =', w, ' energies', [str(x) for x in e[:4]])
print('matrix elements compared', total, ' different', wrong)
if CONTROL: print('RESULT CONTROLS REFUTED' if wrong else 'RESULT CONTROL SURVIVED (WRONG)')
else: print('RESULT PASS' if wrong == 0 else 'RESULT FAIL')

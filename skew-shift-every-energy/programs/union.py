# Reads the result lines that the four programs print (no line of any driver) and does the last step of the proofs in exact rational arithmetic:
# every printed number is moved to the safe side, two heights give a lower bound for L(0) by Lemma 2.1, and the energy intervals are joined.
# usage: union.py first LOGS          Theorem 1 with quad8: the rectangles must cover [0, 3.98] with L >= .002
#        union.py second LOGS         the same for ref4; passes if the covered length is at least the number in second_covered.txt
#        union.py part A B MIN LOGS   the energies [A, B] with L >= MIN, any program
#        union.py zero LOGS           Theorem 2: every program and coupling; two programs must reach each of the three numbers
#        union.py point LAM MIN LOGS  one coupling at energy zero
#        union.py meet LOGS           two programs at the same energy and height must give enclosures that meet
#        union.py known X LOGS        every enclosure must contain a number within 1e-7 of X
# With DAT=folder in the environment, first and second write the data of the figure.
import sys, re, os
from fractions import Fraction as Q
F = r'(\S+)'
R8 = re.compile(rf'RESULT(8|C) ([EL]) lam={F} E={F} \+-{F} other\+-{F} w={F}\+-{F} s={F} mesh \S+ m<=\d+ sub (\d+): PASS lower {F} slope {F} upper {F} \| den {F} ang {F}')
R3 = re.compile(rf'REF3 lam={F}\+-{F} E={F}\+-{F} w={F}\+-{F} s={F} .*: PASS lower {F} slope {F} upper {F} \| den {F} ang {F}')
R4 = re.compile(rf'REF4 E={F} \+-{F} lam={F}\+-{F} w={F}\+-{F} s={F} mesh .*: PASS lower {F} slope {F} upper {F} \| ang {F}')
mode = sys.argv[1]; k = {'part': 5, 'point': 4, 'known': 3}.get(mode, 2); arg = sys.argv[2:k]; rec = []; refused = 0
for f in sys.argv[k:]:
    for l in open(f):
        if not l.startswith(('RESULT8', 'RESULTC', 'REF3', 'REF4')): continue
        m = R8.match(l)
        if m:
            N = int(m[10]); pad = Q(5, 10**8) + Q((25 if m[2] == 'E' else 200) * N, 2**53); D, o = Q(m[5]), Q(m[6])
            name = 'quad8' if m[1] == '8' else 'cone8'; v = [m[3], m[4], m[7], m[8], m[9], m[11], m[12], m[13], m[15]]
            r = (name, Q(v[0]), D if m[2] == 'L' else o, Q(v[1]), D if m[2] == 'E' else o, Q(v[2]), Q(v[3]), Q(v[4]), Q(v[5]) - pad, Q(v[6]), Q(v[7]) + pad, float(v[8]), m[2])
        elif (m := R3.match(l)): r = ('third', *[Q(m[i]) for i in range(1, 8)], Q(m[8]) - Q(1, 10**8), Q(m[9]), Q(m[10]) + Q(1, 10**8), float(m[12]), 'E')
        elif (m := R4.match(l)): r = ('ref4', Q(m[3]), Q(m[4]), Q(m[1]), Q(m[2]), Q(m[5]), Q(m[6]), Q(m[7]), Q(m[8]) - Q(1, 10**8), Q(m[9]), Q(m[10]) + Q(1, 10**8), float(m[11]), 'E')
        else: refused += 1; continue
        rec.append(r)          # name, lam, dlam, E, dE, w, dw, s, lower, slope, upper, angle, moving parameter
def chords(rs):                # best bound from two heights for equal parameters
    G = {}; out = []
    for r in rs:               # only enclosures inside [0, 2]: the bound for the summation error needs this (Section 6 of the paper)
        if r[8] >= 0 and r[10] <= 2: G.setdefault((r[0],) + r[1:7] + (r[12],), []).append(r)
    for key, h in G.items():
        D = key[4] if key[7] == 'E' else key[2]; b = None
        for x in h:
            for y in h:
                if 0 < x[7] < y[7]:
                    v = min((y[7]*(x[8] + x[9]*e) - x[7]*(y[10] + y[9]*e))/(y[7] - x[7]) for e in (-D, D))
                    if b is None or v > b[0]: b = (v, x[7], y[7], min(x[11], y[11]))
        if b: out.append((key, b))
    return out
low = lambda v, n: '%.*f' % (n, (v.numerator * 10**n // v.denominator) / 10**n)
def cover(name, least=Q(2, 1000)):
    ok = lambda r: (name is None or r[0] == name) and r[12] == 'E' and r[1]-r[2] <= Q('.979999') and r[1]+r[2] >= Q('.980001') and r[5]-r[6] <= Q('.4494887') and r[5]+r[6] >= Q('.4494907')
    I = sorted((k_[3]-k_[4], k_[3]+k_[4], b[0], b[1], b[2], b[3]) for k_, b in chords([r for r in rec if ok(r)]) if b[0] >= least)
    return I
def profile(I, a, b):          # best bound on every elementary interval of [a, b]; None = hole
    P = sorted({a, b} | {x for r in I for x in r[:2] if a < x < b}); out = []
    for u, v in zip(P, P[1:]):
        c = [r[2] for r in I if r[0] <= u and r[1] >= v]; out.append((u, v, max(c) if c else None))
    return out
bad = 0
if mode in ('first', 'second', 'part'):
    a, b, least = (Q(arg[0]), Q(arg[1]), Q(arg[2])) if mode == 'part' else (Q(0), Q('3.98'), Q(2, 1000)); name = {'first': 'quad8', 'second': 'ref4', 'part': None}[mode]
    I = cover(name, least); P = profile(I, a, b); L = sum(v-u for u, v, x in P if x is not None); hole = [(u, v) for u, v, x in P if x is None]; val = [(x, u, v) for u, v, x in P if x is not None]
    print(f'{name or "any program"}: {len(rec)} enclosures read, {refused} lines of refused runs, {len(I)} rectangles with L >= {float(least)}, least angle {min([r[5] for r in I] or [0])}')
    if val: m_ = min(val); print(f'least bound {low(m_[0], 7)} for energies {float(m_[1]):.5f} to {float(m_[2]):.5f}')
    print(f'COVERED {low(L, 5)} of {float(b-a):.5f}, {len(hole)} intervals missing', [(round(float(u), 5), round(float(v), 5)) for u, v in hole[:3]]); bad = bool(hole)
    if mode != 'part':
        Z = [Q(z) for z in '0 .135 .24072 .72366 .78366 1.4831 1.57092 1.88 2.46366 3.98'.split()]
        for u, v in zip(Z, Z[1:]):
            p = profile(I, u, v); c = sum(y-x for x, y, z in p if z is not None); z = [z for x, y, z in p if z is not None]; print(f'  {float(u):.5f} to {float(v):.5f}: covered {low(c, 5)} of {float(v-u):.5f}, L >= {low(min(z), 4) if z else "-"}')
    if mode == 'second': need = Q(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'second_covered.txt')).read().split()[0]); bad = L < need; print('needed', float(need), 'COMPLETE' if not hole else 'not complete')
    if os.environ.get('DAT') and mode != 'part':
        with open(os.path.join(os.environ['DAT'], mode + '.dat'), 'w') as g:
            g.write('E L\n'); [g.write(f'{float(u):.5f} {float(x) if x is not None else "nan"}\n{float(v):.5f} {float(x) if x is not None else "nan"}\n') for u, v, x in P]
elif mode in ('zero', 'point'):
    G = Q('.6180339887498949'); need = {Q('.8'): Q('.2044'), Q('.7'): Q('.1519'), Q('.25'): Q('.0056')} if mode == 'zero' else {Q(arg[0]): Q(arg[1])}; seen = {x: set() for x in need}
    for k_, b in sorted(chords([r for r in rec if r[3] == 0 and abs(r[5]-G) <= Q(1, 10**11) and r[6] >= Q(1, 10**9)]), key=lambda t: (-t[0][1], t[0][0])):
        print(f'coupling {float(k_[1])}: {k_[0]} L(0) >= {low(b[0], 5)} (heights {float(b[1])}, {float(b[2])})')
        if k_[1] in need and b[0] >= need[k_[1]]: seen[k_[1]].add(k_[0])
    for x, s in seen.items(): print(f'coupling {float(x)}: {float(need[x])} is reached by', sorted(s)); bad |= len(s) < (2 if mode == 'zero' else 1)
elif mode == 'meet':
    G = {}; n = d = 0
    for r in rec: G.setdefault(r[1:2] + r[3:4] + r[7:8], []).append(r)
    for h in G.values():
        for i, x in enumerate(h):
            for y in h[i+1:]:
                if x[0] != y[0]:
                    n += 1; d += max(x[8], y[8]) > min(x[10], y[10])
    print(f'{n} pairs of enclosures of different programs at the same coupling, energy and height; disjoint: {d}'); bad = n == 0 or d > 0
elif mode == 'known':
    x = Q(arg[0]); t = Q(1, 10**7); print(len(rec), 'enclosures from', sorted({r[0] for r in rec})); bad = not rec or refused > 0 or any(not (r[8]-t <= x <= r[10]+t) or r[10]-r[8] > Q(1, 10**5) for r in rec)
print('UNION', mode, 'BAD' if bad else 'OK'); sys.exit(1 if bad else 0)

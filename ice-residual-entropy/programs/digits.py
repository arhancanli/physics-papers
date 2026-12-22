"""usage: digits.py DIRECTORY [shift].  Reads the RESULT lines of programs A and B and checks the decimals
of the lower bounds of the theorem and of the upper bounds with N = 29. (The upper bounds with N = 31 are checked by n31.py.)
Upper bounds and program B of the lower bounds: from the fractions, in exact integers. Program A of the lower bounds: from its decimals.
With 'shift' every printed bound is made sharper by one unit of its last digit; then no bound may follow from both programs."""
import re, sys
PRINTED = {('lower', 'H', 19): 15070082, ('lower', 'H', 20): 15070250, ('lower', 'C', 20): 15069533, ('upper', 'H'): 15109874, ('upper', 'C'): 15107897}
shift = len(sys.argv) > 2; text = ''.join(open(f'{sys.argv[1]}/{n}.log').read() for n in ('lower_a_H', 'lower_a_C', 'lower_b_H', 'lower_b_C', 'upper_a_H', 'upper_a_C', 'upper_b_H', 'upper_b_C'))
seen = {k: {} for k in PRINTED}
for l in text.splitlines():
    if m := re.match(r'RESULT lower A (.) columns (\d+): W >= (\d)\.(\d{8})', l):
        k = ('lower', m[1], int(m[2]))
        if k in PRINTED: d = PRINTED[k]+shift; seen[k]['A'] = d*10 <= int(m[3]+m[4])
    elif m := re.match(r'RESULT lower B (.) columns (\d+): .*\| (\d+)/(\d+) 2\^(\d+) over (\d+)/(\d+) 2\^(\d+), dE (\d+)', l):
        k = ('lower', m[1], int(m[2]))
        if k not in PRINTED: continue
        d = PRINTED[k]+shift; p1, q1, t1, p2, q2, t2, dE = map(int, m.groups()[2:]); e = 2 if m[1] == 'H' else 1
        # W^(2e) >= (16/2^dE)^e (p1/q1) 2^t1 / ((p2/q2) 2^t2)
        seen[k]['B'] = d**(2*e)*2**(dE*e)*q1*p2*2**t2 <= 10**(14*e)*16**e*p1*q2*2**t1
    elif m := re.match(r'RESULT upper (.) (.) \(.*\| (\d+)/(\d+) over (\d+) oxygens', l):
        k = ('upper', m[2]); d = PRINTED[k]-shift; P, Q, n = int(m[3]), int(m[4]), int(m[5]); seen[k][m[1]] = P*10**(7*n) <= Q*d**n
ok = True
for k, v in seen.items():
    d = PRINTED[k]+(shift if k[0] == 'lower' else -shift); good = v == {'A': True, 'B': True}; ok &= good
    name = {'H': 'Ih', 'C': 'Ic'}[k[1]]; what = f'W({name}) {">=" if k[0] == "lower" else "<="} {d//10**7}.{d%10**7:07d}'+(f' ({k[2]} columns)' if len(k) > 2 else '')
    print(f'{what}: program A {"yes" if v.get("A") else "no"}, program B {"yes" if v.get("B") else "no"}')
if shift:
    refused = all(len(v) == 2 and not all(v.values()) for v in seen.values()); print('REFUSED: no sharper digit follows from both programs' if refused else 'CONTROL NOT REFUSED'); sys.exit(1 if refused else 0)
assert 15068500 < min(PRINTED['lower', 'H', 20], PRINTED['lower', 'C', 20]) and 15070000 < PRINTED['lower', 'H', 19]
print("RESULT digits: all these bounds follow from both programs; Nagle's 1.50685 lies below both lower bounds, 1.50700 below the one for Ih" if ok else 'FAILED'); sys.exit(not ok)

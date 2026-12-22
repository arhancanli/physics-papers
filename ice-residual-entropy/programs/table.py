"""usage: table.py DIRECTORY [shift].  Checks that every entry of Table 5 is the bound of its cylinder rounded UP to five decimals, not more and not less.
N = 15, 21, 25: from the fractions in the logs table_a and table_b, in exact integers, for both programs. N = 29, 31: from the seven decimals of the theorem
and the proposition.  With 'shift' every entry is made larger by one unit of its last digit (still a valid bound, but wrongly rounded) and must be refused."""
import re, sys
TABLE = {('H', 15): 151730, ('H', 21): 151345, ('H', 25): 151229, ('H', 29): 151099, ('H', 31): 151070,
         ('C', 15): 151702, ('C', 21): 151300, ('C', 25): 151171, ('C', 29): 151079, ('C', 31): 151046}
SEVEN = {('H', 29): 15109874, ('C', 29): 15107897, ('H', 31): 15106977, ('C', 31): 15104573}
shift = len(sys.argv) > 2; found = {k: [] for k in TABLE}
for x in 'ab':
    for l in open(f'{sys.argv[1]}/table_{x}.log'):
        m = re.match(r'RESULT upper . (.) \(.*\) N=(\d+) .*\| (\d+)/(\d+) over (\d+) oxygens', l); P, Q, n = map(int, m.groups()[2:]); k = m[1], int(m[2]); d = TABLE[k]+shift
        found[k].append(P*10**(5*n) <= Q*d**n and P*10**(5*n) > Q*(d-1)**n)
for k, s in SEVEN.items(): found[k] = [(TABLE[k]+shift-1)*100 < s <= (TABLE[k]+shift)*100]
assert all(len(v) == (1 if k in SEVEN else 2) for k, v in found.items())
for (l, N), v in found.items(): d = TABLE[l, N]+shift; print(f'{"Ih" if l == "H" else "Ic"} N = {N}: {d//10**5}.{d%10**5:05d} {"is" if all(v) else "is not"} the bound rounded up')
if shift: r = not any(any(v) for v in found.values()); print('REFUSED: every entry is wrongly rounded' if r else 'CONTROL NOT REFUSED'); sys.exit(1 if r else 0)
good = all(all(v) for v in found.values()); print('RESULT table: all ten entries of Table 5 are correctly rounded up' if good else 'FAILED'); sys.exit(not good)

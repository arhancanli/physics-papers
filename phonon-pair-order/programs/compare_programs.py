"""Compares the ROW lines of molecule_a and molecule_b: usage compare_programs.py log_a log_b [more pairs]"""
import sys
bad = rows = 0
for a, b in zip(sys.argv[1::2], sys.argv[2::2]):
    A, B = ([l.split()[1:] for l in open(f) if l.startswith('ROW')] for f in (a, b))
    bad += len(A) != len(B) or not A
    for x, y in zip(A, B):
        rows += 1
        bad += x[:3] != y[:3] or x[7] != y[7] or any(abs(float(p)/float(q)-1) > 1e-4 for p, q in zip(x[3:7], y[3:7]))
print(f'RESULT compare_programs: {rows} rows of the two programs agree within 1e-4; failures {bad}')
sys.exit(int(bad > 0))

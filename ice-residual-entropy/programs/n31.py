"""The upper bounds with N = 31 pending bonds (Proposition 1.2), from the recorded results of the runs.  usage: n31.py [shift]
The two runs need 3.7 GB each. Their results are in n31_runs.txt: the fraction P/Q = max y/x over 48 oxygens and the largest entry of y.
This program does NOT repeat the runs and cannot see a wrong record; verify_all.sh with rerun31 repeats them.
1. No overflow in these runs. The start vector x has entries <= 2^26. A gate with non-negative entries never lowers an entry, so it is enough
   that the exact y = T x is below 2^64, and y <= 2^26 max(T 1). Cut the 48 gates into blocks: if B 1 <= m 1 for every block B, then
   max(T 1) <= product of the m. A block of 12 gates touches at most 24 slots, so m is found on at most 2^24 states, all sectors together.
2. The seven decimals follow from the fractions in exact integers; with 'shift' the last digit is made sharper by one and must be refused."""
import math, os, sys
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from order_a import gates
shift = len(sys.argv) > 1; bad = 0
def block_max(G):
    slots = sorted({s for g in G for s in g}); ax = {s: i for i, s in enumerate(slots)}; n = len(slots); assert n <= 24
    x = np.ones((2,)*n, np.int32)                    # entries stay <= 2^12
    for a, b in G:
        i = [slice(None)]*n; j = [slice(None)]*n; i[ax[a]] = 0; i[ax[b]] = 1; j[ax[a]] = 1; j[ax[b]] = 0
        z = x[tuple(i)]+x[tuple(j)]; x[tuple(i)] = z; x[tuple(j)] = z
    return n, int(x.max())
for line in open(os.path.join(here, 'n31_runs.txt')):
    if line.startswith('#'): continue
    lat, h, M, claim, P, Q, top = line.split(); P, Q, top = int(P), int(Q), int(top); d = int(claim.replace('.', ''))-shift
    N, G, _ = gates(lat, tuple(map(int, h.split(','))), int(M)); assert N == 31 and len(G) == 48
    follows = P*10**(7*48) <= Q*d**48; bad += not follows; name = {'H': 'Ih', 'C': 'Ic'}[lat]
    if shift: print(f'{name} ({h}): W <= {d//10**7}.{d%10**7:07d} {"follows" if follows else "does not follow"}'); continue
    b = [block_max(G[i:i+12]) for i in range(0, 48, 12)]; m = math.prod(v for _, v in b); bound = 2**26*m; ok = bound < 2**64 and top <= bound; bad += not ok
    print(f'{name} ({h}): blocks of 12 gates touch {[n for n, _ in b]} slots, largest entries {[v for _, v in b]}, max(T 1) <= {m} < 2^{math.ceil(math.log2(m)*10)/10}')
    print(f'  every entry of the run <= 2^26 * {m} < 2^{math.ceil(math.log2(bound)*10)/10}, limit 2^64: {"no overflow" if ok else "NOT PROVED"}; largest entry found {top} < 2^{math.ceil(math.log2(top)*10)/10}, factor {2**64//top} below the limit')
    print(f'  W <= ({P}/{Q})^(1/48) <= {claim}: {"follows from the recorded fraction" if follows else "NO"}')
if shift: print('REFUSED: no sharper digit follows' if bad == 2 else 'CONTROL NOT REFUSED'); sys.exit(1 if bad == 2 else 0)
print('RESULT N=31: both upper bounds follow from the recorded fractions (the runs are not repeated here)' if not bad else 'FAILED'); sys.exit(int(bad > 0))

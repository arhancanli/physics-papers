# compares J at rf phase 0: nf.cpp (Lie series in Fourier space, as program A) against period_map.cpp (logarithm of the period map)
import sys
from collections import defaultdict
A=defaultdict(float); B={}
for l in open(sys.argv[1]): v=l.split(); A[tuple(map(int,v[1:7]))]+=float(v[8])
for l in open(sys.argv[2]): v=l.split(); B[tuple(map(int,v[1:7]))]=float(v[7])
worst=0
for d in range(3,17):
    ks=[k for k in set(A)|set(B) if sum(k)==d]
    if not ks: continue
    mx=max(abs(B.get(k,0)) for k in ks); er=max(abs(A.get(k,0)-B.get(k,0)) for k in ks); worst=max(worst,er/mx)
    print("degree",d,"monomials",len(ks),"largest coefficient %.4g"%mx,"largest difference relative to it %.1e"%(er/mx))
print("RESULT compare_j","OK" if worst<1e-8 else "FAIL")

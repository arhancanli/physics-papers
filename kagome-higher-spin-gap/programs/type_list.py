# type_list.py D : partitions with 0, 2, 4, 6 or 8 boxes that occur for Sp(D) (D even) or O(D) (D odd)
import sys
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
d=int(sys.argv[1])
for p in (0,2,4,6,8):
    for l in parts(p,max(p,1)):
        if (len(l)<=d//2) if d%2==0 else len(l)+sum(1 for x in l if x>1)<=d: print(",".join(map(str,l)) or "0")

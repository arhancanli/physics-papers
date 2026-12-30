# the enclosures of E2(0) and of h from pair_point.py and pair_point_b.py must overlap at every point; prints the intersection for h. usage: compare_points.py A.log B.log
import re,sys
def rd(f):
    d={}
    for l in open(f):
        m=re.search(r"J=(\S+) tp=(\S+) V=(\S+) .*E2 in \[(\S+), (\S+)\].*h in \[(\S+), (\S+)\]",l)
        if m: d[m.groups()[:3]]=list(map(float,m.groups()[3:]))
    return d
A,B=rd(sys.argv[1]),rd(sys.argv[2]);ok=len(A)==len(B)==10 and set(A)==set(B)
for k in A:
    a,b=A[k],B[k];o=max(a[0],b[0])<=min(a[1],b[1])+2e-6 and max(a[2],b[2])<=min(a[3],b[3]);ok&=o
    print("J=%s tp=%s V=%s: h in A [%.4f, %.4f], B [%.4f, %.4f], both [%.4f, %.4f] %s"%(*k,a[2],a[3],b[2],b[3],max(a[2],b[2]),min(a[3],b[3]),"ok" if o else "NO OVERLAP"))
print("POINTS AGREE" if ok else "POINTS DO NOT AGREE");sys.exit(not ok)

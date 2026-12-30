# Theorem 1(f): for |cos(kx/2)cos(ky/2)| <= c, E2(K0+k) - E2(K0) >= min over the corners of [e(c) - e* - eps]. For both programs. usage: band_check.py trial_states.txt DIR band_a.log band_b.log
import sys,re;from trial_make import energy
from corners import JL
def readst(fn):
    d={}
    for l in open(fn):
        if l[:5]=="STATE": k=tuple(map(int,l.split()[1:3]))
        if l[:4]=="SUMS": a=l.split()[1:];d[k]=tuple(map(int,a[:5]))+({int(z.split(":")[0]):int(z.split(":")[1]) for z in a[5].split(";")},)
    return d
st=readst(sys.argv[1]);T=[]
for f in sys.argv[3:]:
    B={}
    for l in open(f):
        m=re.match(r"(\S+) \(units J/9\) e\(c\)-e\*:(.*)",l)
        if m: B[m[1]]={float(a):float(b) for a,b in re.findall(r"c=(\S+) (\S+)",m[2])}
    assert len(B)==36;T.append(B)
print("largest difference between the programs %.4f"%max(abs(T[0][n][c]-T[-1][n][c]) for n in T[0] for c in T[0][n]))
for c in sorted(next(iter(T[0].values()))):
    o=[]
    for B in T:
        g=[]
        for (a,b),s in st.items():
            for J in JL[a:a+2]:
                for i in (b,b+1):
                    for w in ("lo","hi"):
                        n="J%s_x%d_%s"%(J,i,w);J0,V,t,tp,ut,us,e=map(float,open("%s/%s.par"%(sys.argv[2],n)).read().split());g.append((B[n][c]-(energy(s,J0,V,t,tp)-e)*9/J0,n))
        o.append(min(g))
    print("c <= %.2f: E2(K0+k) - E2(K0) >= %s (units J/9)"%(c," / ".join("%.4f (%s)"%z for z in o)))

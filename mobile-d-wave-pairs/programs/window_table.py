# evaluates the scans: energies made concave in V with <sum 1/r>; prints the window and the distance to the unbound states
import sys,re,collections
A=collections.defaultdict(lambda: collections.defaultdict(list))
for f in sys.argv[1:]:
    for l in open(f):
        m=re.match(r"n=(\d) J=(\S+) tp=(\S+) V=(\S+) K=(\S+) conf=\d+ Evar=(\S+) PT2=(\S+) inv=(\S+)",l)
        if m: n,J,tp,V=int(m[1]),float(m[2]),float(m[3]),float(m[4]);A[(J,tp)][n].append((V,float(m[6])+float(m[7]),float(m[8]),float(m[7])))
def env(L,V): return min(e+(V-v)*i for v,e,i,p in L)
def zero(f,a,b,n=400):
    xs=[a+(b-a)*k/n for k in range(n+1)];s=[f(x) for x in xs];r=[]
    for k in range(n):
        if (s[k]<0)!=(s[k+1]<0): r.append((xs[k]+xs[k+1])/2)
    return r,s[0],s[-1]
print("  J     t'    t'/J | pair breaks above V/J | four holes below two pairs up to V/J | mid window: V  2E1-E2  E3+E1-2E2  E4-2E2  <1/r>pair  rest(4)")
for (J,tp),d in sorted(A.items(),key=lambda q:(-q[0][0],abs(q[0][1]),q[0][1])):
    if not all(n in d for n in (1,2,3,4)): continue
    e1=min(e for v,e,i,p in d[1]);vs=sorted({v for v,_,_,_ in d[2]});a,b=vs[0],vs[-1]
    E=lambda n,V:env(d[n],V)
    # bound pair: extrapolate linearly with <1/r> of the last bound state
    up,s0,s1=zero(lambda V:2*e1-E(2,V)-0.003*J**0,a,b);lo,q0,q1=zero(lambda V:E(4,V)-2*min(E(2,V),2*e1),a,b)
    ups=("%.3f"%(up[-1]/J)) if up else (">%.2f"%(b/J) if s1>0 else "<%.2f"%(a/J));los=("%.3f"%(lo[0]/J)) if lo else ("<%.2f"%(a/J) if q0>0 else ">%.2f"%(b/J))
    U=up[-1] if up else (b if s1>0 else a);Lo=lo[0] if lo else (a if q0>0 else b);V=(U+Lo)/2
    print("%4g %7.3f %6.2f | %8s | %8s | %6.3f %7.3f %7.3f %7.3f   %.3f   %.3f %s"%(J,tp,tp/J,ups,los,V,2*e1-E(2,V),E(3,V)+e1-2*E(2,V),E(4,V)-2*E(2,V),min(d[2],key=lambda t:t[1]+(V-t[0])*t[2])[2],min(d[4],key=lambda t:t[1]+(V-t[0])*t[2])[3],"" if U>Lo else "NO WINDOW"))

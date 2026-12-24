# Gluing of neighbouring cells from the GLUE lines of the join logs. At a common end x=e both cells use the SAME stored surface S_e and the same unknown (phi,lam) on it; only the weights alpha_i of the norm differ.
# If the solution of cell A (|u|_A <= r_A) satisfies |u|_B <= r_A max alpha^A_i/alpha^B_i <= R_B (radius up to which the contraction of cell B is proved), both solutions coincide.
# usage: glue.py LOG LOG ...   (logs of one program, in order of x)
import sys,json,re
C=[]
for fn in sys.argv[1:]:
    s=open(fn).read(); m=re.search(r'RESULT2? cell (\S+) \[(\S+), (\S+)\] (\w+) GLUE (\{.*\})',s); assert m and m[4]=='OK',fn; C.append((m[1],float(m[2]),float(m[3]),json.loads(m[5])))
C.sort(key=lambda c:c[1]); ok=True
for A,B in zip(C,C[1:]):
    assert A[3]['ends'][1]==B[3]['ends'][0],(A[0],B[0]); f=max(a/b for a,b in zip(A[3]['alpha'],B[3]['alpha'])); g=max(b/a for a,b in zip(A[3]['alpha'],B[3]['alpha'])); q1=A[3]['r']*f*1.001/B[3]['R']; q2=B[3]['r']*g*1.001/A[3]['R']; good=min(q1,q2)<1; ok=ok and good
    print('cells %s|%s at %s: r_A in the norm of B / R_B = %.2e, r_B in the norm of A / R_A = %.2e -> %s'%(A[0],B[0],B[3]['ends'][0],q1,q2,good))
print('RESULT glue: one curve over [%.8f, %.8f], %d cells %s'%(C[0][1],C[-1][2],len(C),'OK' if ok else 'FAIL'))

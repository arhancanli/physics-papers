# Compares the results of the two programs and checks the numbers of the three theorems; prints those of Table 1 and Figure 1. usage: compare.py A.json B.json
# For each state the WEAKER bound of the two programs is used, so that every number is proved by both.
import sys,json
from fractions import Fraction as Fr
A,B=(json.load(open(f)) for f in sys.argv[1:3]); ok=True
def test(name,c):
    global ok; ok=ok and bool(c); print("%-78s %s"%(name,"true" if c else "FAILED"))
key=lambda D:{(Fr(s["mu"]),s["state"]):s for s in D["states"]}
a,b=key(A),key(B); W={}; over=0
for k in a.keys()&b.keys():
    p,q=a[k],b[k]; over+=max(p["lo"],q["lo"])<=min(p["hi"],q["hi"]) and max(p["E"][0],q["E"][0])<=min(p["E"][1],q["E"][1])
    W[k]=dict(lo=min(p["lo"],q["lo"]),hi=max(p["hi"],q["hi"]),E=(min(p["E"][0],q["E"][0]),max(p["E"][1],q["E"][1])))
test("same %d states in both programs, all intervals overlap"%len(W),a.keys()==b.keys() and over==len(a) and len(a)==193)
print(" Z   <1/r12> triplet        <1/r12> singlet        T-S                    E triplet                E singlet"); row={}
for z in range(2,11):
    T,S=W[Fr(1,z),"T"],W[Fr(1,z),"S"]; d=(z*(T["lo"]-S["hi"]),z*(T["hi"]-S["lo"])); e=[z*z*x for x in T["E"]+S["E"]]
    row[z]=dict(T=(z*T["lo"],z*T["hi"]),S=(z*S["lo"],z*S["hi"]),d=d,e=e,K=e[2]-e[1],A=(d[0]-2*(e[1]-e[2]))/z)
    print("%2d [%.5f, %.5f] [%.5f, %.5f] [%.5f, %.5f] [%.6f, %.6f] [%.6f, %.6f]"%(z,*row[z]["T"],*row[z]["S"],*d,*e))
P={2:((0.26812,0.26871),(0.24961,0.25022)),3:((0.46203,0.46219),(0.47601,0.47678))}      # the intervals printed in Theorems 1 and 2
for z in (2,3):
    for i,s in enumerate("TS"): test("Z = %d, %s: interval of the theorem %s contains the bounds of both programs"%(z,s,P[z][i]),P[z][i][0]<=row[z][s][0] and row[z][s][1]<=P[z][i][1])
test("Theorem 1: R_T - R_S >= 0.0179, E_T < E_S",row[2]["d"][0]>=0.0179 and row[2]["e"][1]<row[2]["e"][2])
test("Theorem 1: A_T - A_S >= 0.0381, K_T - K_S >= 0.0292",row[2]["A"]>=0.0381 and row[2]["K"]>=0.0292)
test("Theorem 2: R_T - R_S <= -0.0138, E_T < E_S, A_T > A_S",row[3]["d"][1]<=-0.0138 and row[3]["e"][1]<row[3]["e"][2] and row[3]["A"]>0)
runs=[[r[:3] for r in D["runs"]] for D in (A,B)]
want=[["LESS","0","10/27"],["OPEN","10/27","2/5"],["MORE","2/5","1/2"]]
test("Theorem 3: less for Z >= 2.7, more for 2 <= Z <= 2.5, in both programs",runs[0]==want and runs[1]==want)
test("Theorem 3: triplet lower and nuclear attraction larger for all Z >= 2, in both programs",A["between"] and B["between"])
box=[(x[0],x[1],min(x[2],y[2]),max(x[3],y[3])) for x,y in zip(A["boxes"],B["boxes"])]
test("the same intervals in both programs",[x[:2] for x in A["boxes"]]==[x[:2] for x in B["boxes"]])
print("FIGURE boxes (Z from, Z to, lower, upper bound of <1/r12>_T - <1/r12>_S divided by Z)")
for x in reversed(box): print("BOX %.4f %s %.6f %.6f"%(1/Fr(x[1]),"inf" if Fr(x[0])==0 else "%.4f"%(1/Fr(x[0])),x[2],x[3]))
print("RESULT ok" if ok else "RESULT FAILED")

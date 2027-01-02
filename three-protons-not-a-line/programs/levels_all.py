"""All one-electron levels used in the records, certified again by both programs (Section 4 of the paper): a_levels (balls in double precision, positive definite matrix) and b_levels.certify (python-flint, approximate eigensystem with residual).
usage: levels_all.py LIST.json A.jsonl B.jsonl    env SC"""
import sys, os, json, re, subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from b_levels import certify
L={(x[0],x[1]):x[3] for x in json.load(open(sys.argv[1]))["nodes"]}; A=set(); B=set()
for r in map(json.loads,open(sys.argv[2])):
    if r["ok"] and (r["ia"],r["ib"]) in L:
        for s in r["S"] if "S" in r else [r["s"]]: w=s.split(); A.add((float(w[2]),float(w[4]),float(w[6]),float(w[8]),int(w[10]),int(w[12]),int(w[14])))
for r in map(json.loads,open(sys.argv[3])):
    if r["ok"] and (r["ia"],r["ib"]) in L:
        for m,j,nu in [(0,0,r["nu"])] if r["kind"]=="N0" else [x[:3] for x in r["levels"]]: B.add((r["ia"]/64,r["ib"]/64,0. if r["kind"]=="N0" else r["eps0"],nu,m,j,r.get("M",12)))
A,B=sorted(A),sorted(B); o=subprocess.run([os.environ["SC"]+"/a_levels"],input="".join("%r %r %r %r %d %d %d\n"%x for x in A),capture_output=True,text=True).stdout.strip().split("\n"); na=sum(l.startswith("OK") for l in o[:-1])
nb=sum(certify(a,b,e,M,m,j,nu)[0] for a,b,e,nu,m,j,M in B); same={x[:6] for x in A}=={x[:6] for x in B}
print("levels in the records of A",len(A),"certified again",na,"; of B",len(B),"certified again",nb,"; same levels in both:",same); ok=na==len(A) and nb==len(B)
print("RESULT levels:","OK" if ok else "NOT"); sys.exit(0 if ok else 1)

"""Every record is bound to its node.
Seal: sha256 of all fields of the record; both covering programs refuse a record whose seal does not fit.  (A seal protects against damage, not against somebody who changes a record and computes a new seal; against that only a new computation of the matrix helps, see verify.sh full and stored.)
Counts: the records of program B carry, for every one-electron level, a line with the distances a, b, eps0, the level, the sector and M.  The lines are written only after b_levels.certify has proved the level at these distances.
usage: seal.py IN.jsonl OUT.jsonl     (records of program B: all levels are certified again, the lines are added; all records: the seal is added)"""
import hashlib, json, re, sys
def seal(r): return hashlib.sha256(json.dumps({k:v for k,v in r.items() if k!="seal"},sort_keys=True).encode()).hexdigest()
def sealed(r): return r.get("seal")==seal(r)
def add(r): r["seal"]=seal(r); return r
def needed(r):
    """the levels a record of program B uses: (m, j, nu, eps0, M)"""
    return [(0,0,r["nu"],0.,r.get("M",12))] if r["kind"]=="N0" else [(m,j,nu,r["eps0"],r.get("M",12)) for m,j,nu,_ in r["levels"]]
def count_lines(r):
    from b_levels import certify
    out=[]
    for m,j,nu,e,M in needed(r):
        ok=certify(r["ia"]/64,r["ib"]/64,e,M,m,j,nu)[0]; out.append("%s a %.17g b %.17g eps0 %.17g nu %.17g m %d j %d M %d"%("OK" if ok else "NO",r["ia"]/64,r["ib"]/64,e,nu,m,j,M))
    return out
LINE=re.compile(r"OK a (\S+) b (\S+) eps0 (\S+) nu (\S+) m (\d) j (\d) M (\d+)")
def bound(r):
    """do the count lines of a record of program B prove exactly its levels, at its own distances?"""
    L=[LINE.fullmatch(s) for s in r.get("counts",[])]
    return bool(L) and all(L) and [(int(m[5]),int(m[6]),float(m[4]),float(m[3]),int(m[7])) for m in L]==needed(r) and all(float(m[1])==r["ia"]/64 and float(m[2])==r["ib"]/64 for m in L)
if __name__=="__main__":
    n=bad=0
    with open(sys.argv[2],"w") as o:
        for r in map(json.loads,open(sys.argv[1])):
            if r["ok"] and not ("S" in r or "s" in r): r["counts"]=count_lines(r); bad+=not bound(r)
            o.write(json.dumps(add(r))+"\n"); n+=1
    print("RESULT seal: records",n,"with an unproved level",bad,"OK" if not bad else "NOT"); sys.exit(1 if bad else 0)

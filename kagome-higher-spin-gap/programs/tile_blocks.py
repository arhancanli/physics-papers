# tile_blocks.py BIN [d ...] : for the hexagon tile (6 triangles) and d = 6..15, both flux values, all types: 3*E - E(all closed) >= 0 (certificate by blocks_one.cpp mode allcert)
import subprocess,sys
sys.path.insert(0,__file__.rsplit("/",1)[0])
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
conj=lambda l:[sum(1 for x in l if x>i) for i in range(l[0])] if l else []
def ok(d,l):
    if d%2==0: return len(l)<=d//2
    c=conj(l)+[0,0]; return c[0]+c[1]<=d
n=0;bad=0;ds=[int(x) for x in sys.argv[2:]] or range(6,16)
for d in ds:
    for p in range(0,7):
        for l in parts(p):
            if not ok(d,l): continue
            for f in (0,1):
                r=subprocess.run([sys.argv[1],str(d),"1" if d%2 else "-1","h1",",".join(map(str,l)) or "0",str(f),"6","0.02","1","allcert"],capture_output=True,text=True).stdout.strip().split("\n")[-1]
                n+=1
                if not r.endswith("OK"): bad+=1; print(d,l,f,r)
print("RESULT tile runs",n,"bad",bad,"OK" if not bad else "FAIL")

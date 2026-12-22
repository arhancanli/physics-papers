"""Certified lower bounds, at x=1, for eps_P of ALL 1024 contents of the side-3 chamber (120 classes under the symmetries of the
chamber and global reversal of chirality). Engine: program A of the paper (quadrature with error bounds, program_a.py)."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, os, json, itertools
os.environ['OMP_NUM_THREADS']='1'; os.environ['VECLIB_MAXIMUM_THREADS']='1'
H=os.path.dirname(os.path.abspath(__file__))
import numpy as np
import program_a as A
TRI=[(i,j,0) for i in range(3) for j in range(3-i)]+[(i,j,1) for i in range(2) for j in range(2-i)]
CEN=[(3*i+1,3*j+1) if d==0 else (3*i+2,3*j+2) for i,j,d in TRI]; IX={c:k for k,c in enumerate(CEN)}
PERM=[[IX[tuple((c[0],c[1],9-c[0]-c[1])[p[m]] for m in (0,1))] for c in CEN] for p in itertools.permutations(range(3))]
BONDS=[(a,b) for a in range(9) for b in range(a) if (lambda x,y:x*x+y*y+x*y)(CEN[a][0]-CEN[b][0],CEN[a][1]-CEN[b][1])==3]
HEX=[k for k,t in enumerate(TRI) if t not in ((0,0,0),(2,0,0),(0,2,0))]
def canon(ch): return min(tuple(s*ch[p[k]] for k in range(9)) for p in PERM for s in (1,-1))
def work(key):
    ch,v=key[:9],key[9]; cut=v*int(np.prod([ch[k] for k in HEX]))
    P=A.split(3,{CEN[k]:ch[k] for k in range(9)},{(2,1)} if cut<0 else set())
    up=A.upper(P,1.0,NG); return key,up
NG=int(sys.argv[1]) if len(sys.argv)>1 else 64
# usage: contents_a.py n shard shards  (each result is written at once, so a killed shard loses only the class it was working on; re-run to complete);
#        contents_a.py n merge         (needs all 120 classes)
if __name__=="__main__":
    keys=sorted({canon(ch)+(v,) for ch in itertools.product((1,-1),repeat=9) for v in (1,-1)}); assert len(keys)==120
    parts=H+"/data/contents_a_part%d.jsonl"
    done={}
    for i in range(16):
        if os.path.exists(parts%i):
            for l in open(parts%i): r=json.loads(l); assert r["n"]==NG; done[tuple(r["key"])]=r["up"]
    if sys.argv[2]!="merge":
        i,m=int(sys.argv[2]),int(sys.argv[3]); print("START A n=%d shard %d/%d"%(NG,i,m),flush=True)
        for key in keys[i::m]:
            if key in done: continue
            _,up=work(key); f=open(parts%i,"a"); f.write(json.dumps({"n":NG,"key":list(key),"up":float(up)})+"\n"); f.close()
        print("RESULT shard %d finished"%i,flush=True); sys.exit()
    assert set(done)==set(keys),"%d of 120 classes present"%len(done)
    c0,c1=A.uniform_lower(1.0,240); low=c0+c1; out={}
    for key in keys: out[str(list(key))]=(int(key[9]<0),sum(key[a]!=key[b] for a,b in BONDS),9*(low-done[key])/4)
    json.dump(out,open(H+'/data/contents_a.json','w')); unif=out[str([-1]*9+[1])]
    print("RESULT A: classes",len(out),"uniform control eps=%.5f (must be <=0)"%unif[2],"smallest other %.5f"%min(v[2] for k,v in out.items() if v[0]+v[1]),flush=True)

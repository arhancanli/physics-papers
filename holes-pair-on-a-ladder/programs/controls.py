"""damaged certificates must be refused by both programs. args: python certificate"""
import sys,subprocess,numpy as np,os
py,f=sys.argv[1:3]; z=dict(np.load(f)); tmp=os.path.join(os.environ.get("OUT","."),"damaged.npz"); bad=0
def forbid(d): d["B_0_1_0"]=np.zeros_like(d["B_2_3_0"])
def c2(d): d["c2"]=d["c2"]-.003
def ct(d): d["cT"]=d["cT"]+1e-4
def coup(d): d["P"]=d["P"]*np.array([1,1,.997,1])
def y(d): d["Y_0"]=d["Y_0"]+1e-3*np.eye(len(d["Y_0"]))
def lam(d): d["lam"]=-d["lam"]
for name,h in (("hole pair outside the list",forbid),("c2 too low by .003",c2),("c_T too high",ct),("J_leg changed by .3 per cent",coup),("Y changed",y),("negative lambda",lam)):
    d={q:v.copy() for q,v in z.items()}; h(d); np.savez(tmp,**d)
    for p in ("program_a.py","program_b.py"):
        o=subprocess.run([py,"-B",p,tmp],capture_output=True,text=True).stdout.strip().splitlines(); ok="FAIL" in o[-1] and "PASS" not in o[-1]; bad+=not ok; print(name,"|",p,"|",o[-1][:90],"| refused" if ok else "| NOT REFUSED",flush=True)
os.remove(tmp); print("RESULT CONTROLS","OK" if bad==0 else "BAD")

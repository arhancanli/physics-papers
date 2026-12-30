# three wrong inputs, each for both certificate programs, that must be refused (wrong signs and wrong parity rules are refused inside the other programs)
import json, os, subprocess, sys, tempfile, shutil
H=os.path.dirname(os.path.abspath(__file__)); n=0
def refused(name,cmd,good):
    global n; r=subprocess.run([sys.executable,"-B"]+cmd,capture_output=True,text=True,cwd=H); ok=good not in r.stdout and "RESULT" in r.stdout; n+=ok; print("refused" if ok else "NOT REFUSED",":",name)
with tempfile.TemporaryDirectory() as T:
    for k,(name,f) in enumerate((("polynomial p lowered by 1/1000","p"),("polynomial q raised by 1/1000","q"),("trial vector with one entry changed","v"))):
        d=os.path.join(T,str(k)); shutil.copytree(os.path.join(H,"data"),d); P=json.load(open(d+"/polynomials.json")); V=json.load(open(d+"/trial_vector.json"))
        if f=="p": P["p"][0][0]-=P["p"][0][1]//1000
        if f=="q": P["q"][0][0]+=P["q"][0][1]//1000
        if f=="v": j=max(range(len(V["vector"])),key=lambda i:abs(V["vector"][i])); V["vector"][j]=-V["vector"][j]
        json.dump(P,open(d+"/polynomials.json","w")); json.dump(V,open(d+"/trial_vector.json","w"))
        for a in "ab": refused(name+", program "+a,["certificates_%s.py"%a,d],"ALL OK")
print("RESULT controls:","ALL REFUSED" if n==6 else "PROBLEM")

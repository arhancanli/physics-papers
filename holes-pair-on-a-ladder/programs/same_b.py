"""the two ends of every interval of part (A) must have the same B, lambda, k, n', w"""
import glob; import numpy as np; from cert_io import load
ok=True; pairs={}
for f in sorted(glob.glob("certificates/A_*.npz")): pairs.setdefault(f.split("_at_")[0],[]).append(load(f))
for q,(a,b) in pairs.items():
    s=set(a["B"])==set(b["B"]) and all(np.array_equal(a["B"][t],b["B"][t]) for t in a["B"]) and all(a[t]==b[t] for t in ("lam","k","n1","w")) and a["P"][:2]==b["P"][:2] and all(abs(c["P"][3]-2*c["P"][2])<1e-12 for c in (a,b)); ok&=s; print(q,"J =",a["P"][2],b["P"][2],"same" if s else "DIFFERENT")
print("RESULT SAME","OK" if ok and len(pairs)==4 else "BAD")

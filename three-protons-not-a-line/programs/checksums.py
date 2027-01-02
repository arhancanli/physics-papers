"""every file of this folder against ../SHA256SUMS: a changed program or record is refused"""
import hashlib, os, sys
H=os.path.dirname(os.path.abspath(__file__)); R=os.path.dirname(H); S={}
for l in open(R+"/SHA256SUMS"):
    h,f=l.rstrip("\n").split("  ",1)
    if f.startswith("programs/"): S[f]=h
F={os.path.relpath(os.path.join(d,f),R) for d,_,fs in os.walk(H) if "__pycache__" not in d for f in fs if f!=".DS_Store"}
bad=[f for f in sorted(F|set(S)) if f not in S or f not in F or hashlib.sha256(open(os.path.join(R,f),"rb").read()).hexdigest()!=S[f]]
print("files",len(F),"changed, missing or not listed:",bad); print("RESULT checksums:","OK" if not bad else "NOT"); sys.exit(1 if bad else 0)

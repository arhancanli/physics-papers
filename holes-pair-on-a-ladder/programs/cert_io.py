"""reads a certificate (only arrays of numbers, no code)"""
import numpy as np
def load(f):
    z=np.load(f,allow_pickle=False); C={q:int(z[q]) for q in ("k","n1","w","jhat")}; C.update({q:float(z[q]) for q in ("ehat","cT","muo","lam","c2")}); C["P"]=tuple(float(x) for x in z["P"]); C["Y"]={};C["Wo"]={};C["W"]={};C["B"]={};X={}
    for n in z.files:
        t=n.split("_")
        if t[0] in ("Y","Wo","W") and len(t)==2: C[t[0]][int(t[1])]=z[n]
        elif t[0] in ("X0","X1"): X.setdefault(t[0],{})[int(t[1])]=z[n]
        elif t[0]=="B": C["B"][((int(t[1]),int(t[2])),int(t[3]))]=z[n]
    C["X1"]=[X[q] for q in sorted(X)]; return C

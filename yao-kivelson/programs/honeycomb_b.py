"""Second, separate program for the isotropic honeycomb number (kappa=0): exact closed-walk counts + proved polynomial bounds (bound routine of program_b.py)."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, numpy as np
from fractions import Fraction as Fr
import program_b as b
def walks(s,cut,m):
    n=1
    while 4*s*n<=2*m: n+=1                       # a unit translation needs 2 steps; cell vector s(2,-1) needs 4s steps
    v1=np.array(b.cart(2*s,-s))*n; v2=np.array(b.cart(-s,2*s))*n; B=np.linalg.inv(np.array([v1,v2]))
    key=lambda x,y:tuple(int(round(c*3600*n*s))%(3600*n*s) for c in (np.array([x,y])@B)); V={}; r=3*s*n+2
    for i in range(-r,r):
        for j in range(-r,r):
            for up in (1,0):
                c=b.cart(i+1/3,j+1/3) if up else b.cart(i+2/3,j+2/3); f=np.array(c)@B
                if min(f)>=-1e-9 and max(f)<1-1e-9: V[key(*c)]=(c,up)
    ix={k:t for t,k in enumerate(V)}; N=len(V); assert N==6*s*s*n*n; I=np.zeros((N,3),int); W=np.zeros((N,3),dtype=object); fill=[0]*N; rep={}
    off=[(0,-b.R3/6),(1/4,b.R3/12),(-1/4,b.R3/12)]
    for k,(c,up) in V.items():
        rep.setdefault(b.foldxy(*c,s),ix[k])
        if up:
            for ox,oy in off:
                mx,my=c[0]+ox,c[1]+oy; t2=ix[key(2*mx-c[0],2*my-c[1])]; g=b.foldxy(mx,my,s); sg=-1 if cut and abs(g[0]-cut[0])+abs(g[1]-cut[1])<1e-4 else 1
                t=ix[k]; I[t,fill[t]]=t2; W[t,fill[t]]=sg; fill[t]+=1; I[t2,fill[t2]]=t; W[t2,fill[t2]]=-sg; fill[t2]+=1
    assert set(fill)=={3} and len(rep)==s*s
    v=np.zeros((N,s*s),dtype=object); 
    for q,t in enumerate(rep.values()): v[t,q]=1
    mu=[Fr(1)]
    for _ in range(m): v=sum(W[:,a,None]*v[I[:,a]] for a in range(3)); mu.append(Fr(int((v*v).sum()),s*s))
    return mu
if __name__=="__main__": m=int(sys.argv[1]); M=Fr(3); m0=walks(1,None,m); mv=walks(3,b.cart(1,.5),m); lo=b.poly_bound(m0,M,-1)[1]*M; up=b.poly_bound(mv,M,1)[1]*M; ru=b.poly_bound(m0,M,1)[1]*M
if __name__=="__main__": print("deg %d: moments uniform %s vortex %s; e0 <= %.6f per site; eps_vortex >= %.5f per 9 sites; red (uniform vs itself) %.5f"%(m,[int(z) for z in m0[1:5]],[str(z) for z in mv[1:5]],-float(lo)/2,float((lo-up)*9/2),float((lo-ru)*9/2)))

"""Program 1, second part: the functional W(P) for each content P of the side-3 chamber and the explicit torus size at x=1.
Uses weights_1_geometry.py (exact moments, rational polynomials, breadth-first search) and the certified eps_P of programs A and B."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, os, json, math, itertools, collections
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import numpy as np
from weights_1_geometry import *
RV=7.0; MM=12
mu=moments(26); lam=[float(z)*(1+1e-12) for z in christoffel(mu,MM)]
g,R0=0.82,2*S3+2; eta=math.acosh((R0*R0+g*g)/(R0*R0-g*g))
def L_(d):                                   # bound on lam_d, d even
    d=2*(int(d)//2)
    if d<=0: return 1.
    return lam[d//2] if d<=2*MM else lam[MM]*min(1.,4*math.exp(-eta*(d-2*MM)))
TRI=[(i,j,0) for i in range(3) for j in range(3-i)]+[(i,j,1) for i in range(2) for j in range(2-i)]
BOX=19
def table(face):
    """d(b,face) for bonds near the face: the largest even d such that all closed-walk sums of length <=2d at both ends agree with the vortex-free ones"""
    B,ix,nb,rho,red,c0=cover_dist(face,BOX); C=np.array([centre(*s[:3]) for s in B]); r=np.hypot(*(C-c0).T); out={}
    near=[k for k in range(len(B)) if r[k]<=RV+.01]; rh={k:red(k,70) for k in near}
    ok=all(rh[k]>=4*S3*r[k]-1-1e-9 for k in near); par=sorted({rh[k] for k in near})[:6]
    for k in near:
        s=B[k]
        if s[2]!=0 or ix[outer(s)] not in rh: continue
        out[s]=2*((min(rh[k],rh[ix[outer(s)]])-1)//4)
    return out,ok,par,len(near)
T0,o1,p0,n0=table(('t',0,0,0)); T1,o3,p1,n1=table(('t',0,0,1)); V0,o5,p2,n2=table(('p',1,1))
print("moments (h0/2)^(2n):",mu[:7],"lam_d d=0,2,..:",["%.5f"%z for z in lam]," eta=%.4f"%eta)
print("near sites %d+%d+%d; smallest detecting lengths: triangle %s %s vortex %s; Euclidean bound rho>=4sqrt3 r-1: %s %s %s"%(n0,n1,n2,p0,p1,p2,o1,o3,o5)); assert o1 and o3 and o5
G=np.array(cart(1,1)); RN=7.9; ROUT=30
bonds=[(i,j,0,a) for i in range(-45,46) for j in range(-45,46) for a in range(3)]
def mid(s): return (np.array(centre(*s[:3]))+np.array(centre(*outer(s)[:3])))/2
allb=[(s,mid(s)) for s in bonds]; allb=[(s,m,float(np.hypot(*(m-G)))) for s,m in allb]
nearb=[z for z in allb if z[2]<=RN]; farb=[z for z in allb if RN<z[2]<=ROUT]
def dE(r): return 2*(max(0,math.ceil(4*S3*r-1-1e-9)-1)//4)           # even d with 2d<=rho-1
def tail(w,off):                              # bonds outside the near set, distance to any defect >= r-off
    S=[0.,0.,0.]
    for s,m,r in farb: S[colour(s)]+=w*L_(dE(r-off))
    # beyond ROUT: at most 1.2*2*pi*r dr bonds per colour in a ring (generous), lam decays by exp(-eta*2) at least per unit length
    rest=w*1.3*2*math.pi*(ROUT+3)/(eta*2)*2*L_(dE(ROUT-off-1)); return [z+rest for z in S]
TT,TV=tail(1.5,1.1548+.2888),tail(4.5,.2888); print("tails per colour: triangles",["%.5f"%z for z in TT],"vortex",["%.5f"%z for z in TV])
# distances D(b,t), d(b,t) for all near bonds and the nine triangles of the chamber (by translation)
RH=9.; DCAP=24
def adj(t): i,j,d=t; return [(i,j-1,1),(i,j,1),(i-1,j,1)] if d==0 else [(i,j+1,0),(i,j,0),(i+1,j,0)]
def order(s):
    """for a bond s: triangle t -> Phi(t)=(d~,r). d~<=d is made monotone: every triangle not touching s has a neighbour with smaller Phi."""
    o=outer(s); m=mid(s); Ph={}
    for i in range(s[0]-11,s[0]+12):
        for j in range(s[1]-11,s[1]+12):
            for d in (0,1):
                t=(i,j,d); r=math.dist(centre(*t),m)
                if r>RH: continue
                z=(T0 if d==0 else T1).get((s[0]-i,s[1]-j,0,s[3])); rr=min(math.dist(centre(*x[:3]),centre(*t)) for x in (s,o))
                Ph[t]=[min(DCAP,z if z is not None else dE(rr)),round(r,7)]
    for t in sorted(Ph,key=lambda t:-Ph[t][1]):
        if t in (s[:3],o[:3]): continue
        n=min(adj(t),key=lambda q:math.dist(centre(*q),m)); assert Ph[n][1]<Ph[t][1]; Ph[n][0]=min(Ph[n][0],Ph[t][0])
    return Ph
assert dE(RH-.3)>=DCAP
info=[]; Lself=max(L_(min(T0[k] for k in T0 if (k[:3]!=(0,0,0)) and outer(k)[:3]!=(0,0,0))),max(L_(T0[k]) for k in T0 if (0,0,0) in (k[:3],outer(k)[:3])))
print("a mismatched bond itself: lam=%.4f"%Lself)
for s,m,r in nearb:
    o=outer(s); ends=[TRI.index(x[:3]) if x[:3] in TRI else None for x in (s,o)]; Ph=order(s); row=[]
    for t in TRI:
        z=Ph.get(t); row.append((tuple(z),L_(z[0])) if z else ((DCAP+1,math.dist(centre(*t),m)),L_(dE(math.dist(centre(*t),m)-.2888))))
    v=V0.get(s); rr=min(math.dist(centre(*x[:3]),tuple(G)) for x in (s,o)); lv=L_(v) if v is not None else L_(dE(rr))
    info.append((colour(s),ends,row,lv))
INNER=[(a,b) for a in range(9) for b in range(a) if abs(math.dist(centre(*TRI[a]),centre(*TRI[b]))-1/S3)<1e-6]; assert len(INNER)==9
def W(ch,v):
    S=[0.,0.,0.]; mis=[(a,b) for a,b in INNER if ch[a]!=ch[b]]
    for col,ends,row,lv in info:
        e=[ch[k] for k in ends if k is not None]
        val=0.
        if len(e)==2 and e[0]!=e[1]: val=1.5*Lself                    # the bond is itself a defect
        else:
            for a,b in mis:
                for t1,t2 in ((a,b),(b,a)):                           # t2 = triangle of opposite chirality, t1 = its neighbour with smaller Phi, chirality of the bond
                    if row[t1][0]<row[t2][0] and (not e or ch[t1]==e[0]): val=max(val,1.5*row[t2][1])
        if v<0: val=max(val,4.5*lv)
        S[col]+=val
    for c in range(3): S[c]+=(TT[c] if mis else 0)+(TV[c] if v<0 else 0)
    S.sort(reverse=True); return math.pi*max(S[0]/2,(S[0]+S[1])/3+S[2]/6),S
if __name__=="__main__":
    from scipy.optimize import linprog
    res={}
    for name in ("a","b"):
        f=H+"/data/contents_%s.json"%name
        if not os.path.exists(f): print("missing",f); continue
        D={tuple(json.loads(k)):v for k,v in json.load(open(f)).items()}; rows=[]
        for k,(nv,nd,eps) in D.items():
            if nv+nd==0: continue
            w,S=W(k[:9],k[9]); assert nd==sum(k[a]!=k[b] for a,b in INNER); rows.append((w/eps,w,eps,nv,nd,k,S))
        rows.sort(reverse=True); print("program",name.upper(),len(rows),"contents; L_pos = max W/eps = %.2f"%rows[0][0])
        for r in rows[:5]: print("   W/eps=%.1f W=%.3f eps=%.5f nv=%d nd=%d S=%s"%(r[0],r[1],r[2],r[3],r[4],["%.3f"%z for z in r[6]]),r[5])
        q=linprog([0,0,-1],A_ub=[[r[3],r[4],0] for r in rows]+[[-2/9,0,1],[0,-6/9,1]],b_ub=[r[2] for r in rows]+[0,0],bounds=[(0,None)]*3)
        print("   cost: alpha_v=%.5f alpha_d=%.5f  c1=min(2/9 alpha_v, 2/3 alpha_d)=%.5f"%tuple(q.x)); res[name]=(rows[0][0],q.x[2])
    json.dump(res,open(H+"/data/torus_size.json","w"))

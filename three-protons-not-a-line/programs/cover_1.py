"""Covering (Section 6 of the paper), program 1: rational numbers, no floating point in the decision.
usage: cover_1.py LIST.json planned | cover_1.py LIST.json RECORDS.jsonl...
LIST.json: nodes [ia,ib,flag,z], rects [a-,a+,b-,b+,node,swapped,t,f,g].  Levels: 'planned' uses z of the list (tests the geometry only);
otherwise every node of the list needs a line of a record file (format of program A or of program B) that proves a level >= z; the lines are examined here again. Lines of failed attempts are refused and counted.
Checked: (1) for every rectangle the number v (an upper bound of E at the node if a minimiser lay in the rectangle) is <=0 and < min(z,0), corner by corner in monotone quantities;
(2) the rectangles cover the whole region 1/8<=a<=b<=19 and the strip 11<=a<=b, 19<=b<=20 (exact break points)."""
import json, sys, re, bisect, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from seal import sealed, bound
from fractions import Fraction as Q
R0=Q(13433,10000); S=Q(115901,100000); assert S*S>=R0
def U(a,b): return 1/a+1/b+1/(a+b)
# ramp profile w on [0,1]: w''=-CI[i] on [i/4,(i+1)/4], w(1)=1, w'(1)=0; the CI are chosen such that w(0)=0
CI=[Q(29,5),Q(12,5),Q(17,10),Q(3,2)]
def wval(x):
    """w(x), w'(x) exactly"""
    i=min(3,int(x*4)); w,s,e=Q(1),Q(0),Q(1)
    for k in range(3,i,-1): h=Q(1,4); w,s,e=w-s*h-CI[k]*h*h/2,s+CI[k]*h,e-h
    h=e-x; return w-s*h-CI[i]*h*h/2,s+CI[i]*h
assert wval(Q(0))[0]==0; SLOPE=wval(Q(0))[1]
MEAN=sum((wval(Q(k,4))[0]+4*wval(Q(2*k+1,8))[0]+wval(Q(k+1,4))[0])/24 for k in range(4)); MM=1-MEAN        # Simpson is exact for the quadratic pieces
NE,KX=140,48; XS=[[(wval(Q(i,4)+Q(q,4*KX)),wval(Q(i,4)+Q(q+1,4*KX)) if q+1<KX or i==3 else wval(Q(i+1,4))) for q in range(KX)] for i in range(4)]
fl=lambda x,up:Q(__import__("math").floor(x*10**9)+(1 if up else 0),10**9)
def table(sg):
    """G[k]>= sup_x (c/4) e |(1+sg e w)^-3-1| - (5/8) e^2 w'^2 (1+sg e w)^-4 for all 0<=e<=(k+1)/200"""
    G=[];m=Q(0)
    for k in range(NE):
        e0,e1=Q(k,200),Q(k+1,200)
        for i in range(4):
            for (w0,s0),(w1,s1) in XS[i]:                              # w grows, w' falls on the piece
                a=CI[i]/4*e1*abs((1+sg*e1*w1)**-3-1); lo=min((1+sg*e*w)**-4 for e in (e0,e1) for w in (w0,w1)); m=max(m,fl(a-Q(5,8)*e0*e0*s1*s1*lo,1))
        G.append(m)
    return G
GT={1:table(1),-1:table(-1)}; GT[-1]=[max(x,y) for x,y in zip(GT[1],GT[-1])]
def v_of(rect,a1,b1,t,f,g):
    a,A,b,B=rect; dev=lambda y,l,h:max(abs(y/l-1),abs(y/h-1)); pa,pb=a1*t>=A,b1*t>=B                 # y/x-1 is monotone in x; pa: displacement outward on the whole rectangle
    al,be,ga=dev(a1*t,a,A),dev(b1*t,b,B),dev((a1+b1)*t,a+b,A+B); sa,sb=al/(1-MM*f),be/(1-MM*g); s1=max(sa,sb); ha,hb=1/(f*a),1/(g*b); s2=SLOPE*max(sa*ha,sb*hb)
    if not (s1<Q(69,100) and 0<t<2 and 0<f<=1 and 0<g<=1): return Q(1)
    kin=lambda e,p:e*e*(3+2*e)/(1+e)**2 if p else e*e*(3-2*e)/(1-e)**2; G=lambda e,p:GT[1 if p else -1][int(e*200)]
    LT=max(kin(sa,pa),kin(sb,pb))*R0+2*max(G(sa,pa)*ha**2,G(sb,pb)*hb**2); pot=s1**2/(1-s1)**3*(S+(S+2*R0+U(a,b))/24); up=al**2/(a1*t)+be**2/(b1*t)+ga**2/((a1+b1)*t)
    return -R0*(2*t-t*t)+abs(t*t-t)*(2*s1*R0+s2*S)+t*t*LT+t*pot+t*up
D=lambda s:Q(float(s))                                                        # programs read doubles: the exact value of the double
def level_a(r):
    """exact lower bound of E at the node proved by a record of program A, or None"""
    if not r.get("ok") or not sealed(r): return None
    a,b=Q(r["ia"],64),Q(r["ib"],64); P={}
    for s in (r["S"] if "S" in r else [r["s"]]):
        m=re.fullmatch(r"OK a (\S+) b (\S+) eps0 (\S+) nu (\S+) m (\d) j (\d) M \d+ pivot (\S+)",s.strip())
        if not m or D(m[1])!=a or D(m[2])!=b or not float(m[7])>0: return None
        P[int(m[5]),int(m[6])]=(D(m[4]),float(m[3]))
    if r["kind"]=="N0": u=2*P[0,0][0]+U(a,b); return u if P[0,0][1]==0 and abs(u-Q(r["z"]))<Q(1,10**9) else None
    w=r["Q"].split(); z=D(w[w.index("z")+1]); N=int(w[w.index("nd")+1]); e=float(w[w.index("eps0")+1]); k=w.index("Q")+1; X={}
    if any(x[1]!=e for x in P.values()) or z!=Q(r["z"]): return None
    for p in range(N):
        for q in range(p+1): X[p,q]=(D(w[k]),D(w[k+1])*Q(102,100)+abs(D(w[k]))/2**51); k+=2
    return z if counts_ok({x:P[x][0] for x in P},N,z-U(a,b)) and negdef(X,N) else None
def negdef(X,N):
    """-X positive definite for all matrices with entries in the balls: midpoint matrix minus (sum of radii) Id, by elimination"""
    rho=sum(X[max(p,q),min(p,q)][1] for p in range(N) for q in range(N)); A=[[-X[max(p,q),min(p,q)][0]-(rho if p==q else 0) for q in range(N)] for p in range(N)]
    for i in range(N):
        if not A[i][i]>0: return False
        for p in range(i+1,N): c=A[p][i]/A[i][i]; A[p]=[x-c*y for x,y in zip(A[p],A[i])]
    return True
def counts_ok(P,N,lam):
    """P[m,j]=nu: at most j levels below nu in the sector m.  Fewer than or equal N exchange-symmetric pairs with L_z=0 below lam?"""
    J=0
    while (0,J) in P: J+=1
    if J<2 or (1,0) not in P or not 2*P[1,0]>=lam: return False
    al=[P[0,i] for i in range(J)]; al=[max(al[:i+1]) for i in range(J)]        # level i+1 >= al[i]
    return al[0]+al[-1]>=lam and al[-1]<0 and sum(1 for i in range(J-1) for k in range(i,J-1) if al[i]+al[k]<lam)<=N
def level_b(r):
    """the same for a record of program B"""
    if not r.get("ok") or not sealed(r) or not bound(r): return None
    a,b=Q(r["ia"],64),Q(r["ib"],64); z=Q(r["z"])
    if r["kind"]=="N0": return z if 2*Q(r["nu"])+U(a,b)>=z else None
    if not all(x[3] for x in r["levels"]): return None
    P={(x[0],x[1]):Q(x[2]) for x in r["levels"]}; h=r["form"][0].split(); N=int(h[h.index("nd")+1])
    if float(h[h.index("eps0")+1])!=r["eps0"] or N!=int(r["kind"][1:]): return None
    if h[1:4]!=["%.17g"%float(-a),"0","%.17g"%float(b)] or D(h[h.index("z")+1])!=z: return None
    w=r["form"][1].split()[1:]; X={}; k=0
    for p in range(N):
        for q in range(p+1): l,u=D(w[k])-abs(D(w[k]))/10**11,D(w[k+1])+abs(D(w[k+1]))/10**11; X[p,q]=((l+u)/2,(u-l)/2); k+=2
    return z if counts_ok(P,N,z-U(a,b)) and negdef(X,N) else None
def main():
    L=json.load(open(sys.argv[1])); nodes=L["nodes"]; lev={}; seen=0; bad=0
    if sys.argv[2]=="planned": lev={(x[0],x[1]):Q(x[3]) for x in nodes}
    else:
        for fn in sys.argv[2:]:
            for l in open(fn):
                r=json.loads(l); seen+=1; z=(level_a if ("S" in r or "s" in r or r.get("kind")=="none") else level_b)(r)
                if z is None: bad+=1; continue
                k=(r["ia"],r["ib"]); lev[k]=max(z,lev.get(k,z))
    miss=[x for x in nodes if not lev.get((x[0],x[1]),Q(-99))>=Q(x[3])-Q(1,10**9)]; worst=Q(9); fail=[]
    for r in L["rects"]:
        rect=tuple(Q(x) for x in r[:4]); n=nodes[r[4]]; a1,b1=Q(n[0],64),Q(n[1],64); a1,b1=(b1,a1) if r[5] else (a1,b1); v=v_of(rect,a1,b1,Q(r[6]),Q(str(r[7])),Q(str(r[8]))); z=lev.get((n[0],n[1])); s=None if z is None else min(z,Q(0))-v
        if v>0 or s is None or not s>0: fail.append((float(v),[float(x) for x in r[:4]],n[:2]))
        else: worst=min(worst,s)
    xs=sorted({Q(x) for r in L["rects"] for x in r[:4]}|{Q(1,8),Q(11),Q(19),Q(20)}); ix={x:i for i,x in enumerate(xs)}; n=len(xs)-1; cov=[0]*(n+1); hole=[]   # row by row
    rows=[[] for _ in range(n)]
    for r in L["rects"]:
        for i in range(ix[Q(r[0])],ix[Q(r[1])]): rows[i].append((ix[Q(r[2])],ix[Q(r[3])]))
    i0,i1,i2,i11=ix[Q(1,8)],ix[Q(19)],ix[Q(20)],ix[Q(11)]      # 1/8<=a<=b<=19 and the strip 11<=a<=b, 19<=b<=20
    for i in range(i0,i2):
        need=i2 if i>=i11 else i1
        p=i                                        # cells (i,j) with j>=i are needed (they contain points a<=b)
        for l,h in sorted(rows[i]):
            if l>p: break
            p=max(p,h)
        if p<need: hole.append((float(xs[i]),float(xs[p])))
    print("nodes",len(nodes),"certificate lines",seen,"refused",bad,"nodes without sufficient level",len(miss),"rectangles",len(L["rects"]),"failing",len(fail),"holes",len(hole),"smallest surplus %.6f"%float(worst)); print("missing nodes",[x[:3] for x in miss][:12],"first failures",fail[:2])
    print("RESULT cover:",("COMPLETE%s: no minimiser on a line with E<=-1.3433 and 1/8<=a<=b<=19"%(" (planned levels only, geometry test)" if sys.argv[2]=="planned" else "")+" and on the strip 11<=a<=b, 19<=b<=20") if not miss and not fail and not hole else "NOT COMPLETE"); return not miss and not fail and not hole
if __name__=="__main__": sys.exit(0 if main() else 1)

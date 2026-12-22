"""Second program for the functional J(P) (W in the code): lam_d from exact moments (Hankel inverse), detecting lengths rho_f by an automaton on the double cover, W(P) with a cruder monotone order."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, math, scipy.sparse as sp, sys; from flint import fmpq_mat, fmpq; from common_c import *
R0=2*S3+2; g=.82; et=math.acosh((R0*R0+g*g)/(R0*R0-g*g))
def nbr(s):                                     # outer partner of (i,j,d,c)
    i,j,d,c=s; a,b=DN[c]; return (i+a,j+b,1,c) if d==0 else (i-a,j-b,0,c)
OPP=[(1,2),(2,0),(0,1)]
sg={}
for a,b in CCW: sg[(a,b)]=1; sg[(b,a)]=-1
def moments(nm,x=1):
    v={(0,0,0,0):1}; out=[1]
    for _ in range(nm):
        w={}
        for s,z in v.items():
            i,j,d,c=s; o=nbr(s); w[o]=w.get(o,0)+(x if d==0 else -x)*z*(-1)
            for e in OPP[c]: q=(i,j,d,e); w[q]=w.get(q,0)+sg[(c,e)]*z*(-1)
        v=w; out.append(sum(z*z for z in v.values()))
    return out                                  # <j|(h/2)^(2n)|j> = |(A/2)^n e_j|^2
NM=40; mu=moments(NM); print("moments",mu[:7])
def lamd(n): M=fmpq_mat(n+1,n+1,[fmpq(mu[i+j]) for i in range(n+1) for j in range(n+1)]); return float(M.inv()[0,0]**-1)
lam=[lamd(n)*(1+1e-13) for n in range(NM//2+1)]; print("lam_d, d=0,2,..:",["%.5f"%z for z in lam[:13]],"... lam_40=%.2e; closed bound at 40: %.2e"%(lam[20],4*lam[12]*math.exp(-et*16)))
def LAM(d):
    if d<=0: return 1.
    return lam[d//2] if d<=40 else 4*lam[20]*math.exp(-et*(d-40)) if 4*math.exp(-et*(d-40))<1 else lam[20]
# --- rho_f on the double cover. states: (site, sheet, kind) kind 0: free, 1/2: one inner step (orientation +/-), 3: two inner steps
R=8; cells=[(i,j) for i in range(-R-3,R+4) for j in range(-R-3,R+4)]; ST=[(i,j,d,c) for i,j in cells for d in (0,1) for c in range(3)]; ix={s:k for k,s in enumerate(ST)}; ns=len(ST)
nxt={0:2,2:1,1:0}                               # counterclockwise successor of a colour
def rho(face,srcs,nmax=44):
    if face=='v': cut_in=None; ray=(0,0)         # vortex at the origin; ray along +a1 crosses colour-1 bonds q=(m,0), m>=0
    if face=='u': cut_in=((0,0,0),(0,2)); ray=(1,0)     # up triangle (0,0): inner bond (1,3) faces the corner q+a1
    if face=='d': cut_in=((0,0,1),(0,1)); ray=(1,1)     # down triangle (0,0): inner bond (1,2) faces the corner q+a1+a2
    r=[];c=[]
    st=lambda k,s,t:8*k+4*s+t
    for k,s in enumerate(ST):
        i,j,d,col=s; o=nbr(s)
        if o in ix:
            q=(i,j) if d==0 else o[:2]; f=int(col==0 and q[1]==ray[1] and q[0]>=ray[0])
            for sh in (0,1):
                for t in range(4): r.append(st(ix[o],sh^f,0)); c.append(st(k,sh,t))
        for sh in (0,1):
            for t in (0,1,2):
                for o_,succ in ((1,nxt[col]),(2,[a for a in nxt if nxt[a]==col][0])):
                    if t and t!=o_: continue
                    f=int(cut_in is not None and s[:3]==cut_in[0] and {col,succ}==set(cut_in[1])); r.append(st(ix[(i,j,d,succ)],sh^f,o_ if t==0 else 3)); c.append(st(k,sh,t))
    M=sp.csr_matrix((np.ones(len(r),dtype=np.float32),(r,c)),shape=(8*ns,8*ns)); X=np.zeros((8*ns,len(srcs)),dtype=np.float32)
    for a,s in enumerate(srcs): X[st(ix[s],0,0),a]=1
    out=np.full(len(srcs),nmax+2)
    for n in range(1,nmax+1):
        X=np.minimum(M@X,1)
        if n%2==0:
            for a,s in enumerate(srcs):
                if out[a]>nmax and X[st(ix[s],1,0):st(ix[s],1,0)+4,a].any(): out[a]=n
    return dict(zip(srcs,out.tolist()))
RN=5.6; RHO={}
for f,c0 in (('v',xy((0,0))),('u',cxy((0,0,0))),('d',cxy((0,0,1)))):
    src=[s for s in ST if np.hypot(*(cxy(s[:3])-c0))<=RN]; RHO[f]=rho(f,src); 
    e=min(RHO[f][s]-(4*S3*np.hypot(*(cxy(s[:3])-c0))-1) for s in src); print(f,len(src),"min rho",min(RHO[f].values()),"largest",max(RHO[f].values()),"; rho-(4sqrt3 r-1) >= %.3f"%e)
def dof(f,q,c,off=(0,0)):
    """d(b,f) for bond (q,c) and face f translated by off"""
    i,j=q[0]-off[0],q[1]-off[1]; a=(i,j,0,c); b=nbr(a); c0={'v':xy((0,0)),'u':cxy((0,0,0)),'d':cxy((0,0,1))}[f]; m=99
    for s in (a,b): m=min(m,RHO[f].get(s) or math.ceil(4*S3*np.hypot(*(cxy(s[:3])-c0))-1-1e-9))
    return 2*((m-1)//4)
def build(quiet=False):
    G=xy((1,1)); B=[((i,j),c) for i in range(-30,33) for j in range(-30,33) for c in range(3)]; near=[b for b in B if np.hypot(*(midb(*b)-G))<=7.5]; far=[b for b in B if 7.5<np.hypot(*(midb(*b)-G))<=22]
    dE=lambda r:2*((math.ceil(4*S3*r-1-1e-9)-1)//4)
    tail=np.zeros((2,3))
    for b in far:
        r=np.hypot(*(midb(*b)-G)); tail[0,b[1]]+=1.5*LAM(dE(r-1.1548-.2888)); tail[1,b[1]]+=4.5*LAM(dE(r-.2888))
    tail+=4.5*4*math.pi*25*2/(et*2)*LAM(dE(20.))            # beyond 22: far below 1e-6
    print("tails",tail.round(5).tolist())
    LS=0; rows=[]; allT=[(i,j,d) for i in range(-14,15) for j in range(-14,15) for d in (0,1)]
    mono={}                                     # per colour: list of triangles near the bond (0,0),c with r and d; d~(t)=min over g with r(g)>=r(t)
    for c in range(3):
        m=midb((0,0),c); L=[]
        for t in allT:
            r=np.hypot(*(cxy(t)-m))
            if r<=9: L.append((round(float(r),9),dof('ud'[t[2]],(0,0),c,t[:2]),t))
        L.sort(); touch=[z for z in L if z[0]<.3]; assert len(touch)==2
        LS=max(LS,max(LAM(z[1]) for z in touch)); dd={}; cur=99
        for r,d,t in reversed(L): dd[t]=(r,d)
        rs=sorted({z[0] for z in L},reverse=True); cur=dE(9-.3); best={}
        for r in rs: cur=min([cur]+[z[1] for z in L if z[0]==r]); best[r]=cur
        mono[c]={z[2]:(z[0],best[z[0]]) for z in L}; raw=dd
        ok=all(any(np.hypot(*(cxy(u)-m))<z[0]-1e-9 for u in ([(z[2][0]+a,z[2][1]+b,1) for a,b in DN] if z[2][2]==0 else [(z[2][0]-a,z[2][1]-b,0) for a,b in DN])) for z in L[2:]); assert ok
        print("colour",c+1,"every triangle not touching b has a neighbour strictly closer to b:",ok,"; (r,d,d~):",[(round(z[0],3),z[1],best[z[0]]) for z in L[2:14]])
    print("a mismatched bond itself: lam <= %.4f"%LS); info=[]
    for (q,c) in near:
        ends=[TRI.index(t) if t in TRI else None for t in ((*q,0),(q[0]+DN[c][0],q[1]+DN[c][1],1))]; row=[]
        for t in TRI:
            z=mono[c].get((t[0]-q[0],t[1]-q[1],t[2])); row.append((z[0],LAM(z[1])) if z else (99.,LAM(dE(9-.3))))
        info.append((c,ends,row,LAM(dof('v',q,c,(1,1)))))
    def W(ch,v):
        S=np.zeros(3); mis=[(a,b) for a,b in INNER if ch[a]!=ch[b]]
        for c,ends,row,lv in info:
            e=[ch[k] for k in ends if k is not None]; val=0
            if len(e)==2 and e[0]!=e[1]: val=1.5*LS
            else:
                for a,b in mis: val=max(val,1.5*(row[a] if row[a][0]>=row[b][0] else row[b])[1])     # t2 = the farther one; no use of chirality
            if v<0: val=max(val,4.5*lv)
            S[c]+=val
        S+=(tail[0] if mis else 0)+(tail[1] if v<0 else 0); S=np.sort(S)[::-1]; return math.pi*max(S[0]/2,(S[0]+S[1])/3+S[2]/6)
    out={}
    for ch in itertools.product((1,-1),repeat=9):
        for v in (1,-1):
            k=canon(ch,v)
            if k not in out: out[k]=W(k[:9],k[9])
            if np.random.rand()<.05: assert abs(W(ch,v)-out[k])<2e-2*max(1,out[k]),(W(ch,v),out[k])
    if quiet: return out,LS
    print(len(out),"classes; W range",min(out.values()),max(out.values()))
if __name__=="__main__": build()

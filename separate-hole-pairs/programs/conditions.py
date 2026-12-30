# Conditions (C1), (C3), (C4) of the paper, cell by cell. usage: conditions.py trial_states.txt points.txt LOGPATTERN
# (1) recomputes the sums of the trial states by a second method (pairs of states, translation by explicit comparison)
# (2) epsbar = max over the corners of  e2_up - (3.5J+V-2 lam);  (3) looks for a0, d and prints both sides of C1, C3, C4
import sys, math
from fractions import Fraction as Fr
def load(fn):
    st=[];cur=None
    for l in open(fn):
        if l.startswith("STATE"): cur=[];hd=l.split()
        elif l.startswith("SUMS"): st.append((int(hd[1]),hd[2],hd[3],cur,l.split()[1:]))
        else:
            h,F,x=l.split("|");P=lambda s:tuple(tuple(map(int,p.split(","))) for p in s.split());cur.append((P(h),frozenset(P(F)),int(x)))
    return st
def adj(p,q): return abs(p[0]-q[0])+abs(p[1]-q[1])==1
def sums2(v):
    N=sum(x*x for h,F,x in v);A=B=T=0;C={}
    for h,F,x in v:
        if len(h)==2:
            A+=x*x*adj(*h);r=(h[0][0]-h[1][0])**2+(h[0][1]-h[1][1])**2;C[r]=C.get(r,0)+x*x
        S=set(F);per=4*len(F)-2*sum(1 for p in F for q in F if p<q and adj(p,q))-sum(1 for p in F for q in h if adj(p,q));B+=per*x*x
    # hop: one hole moves from p to a neighbour q; label of p after the hop = 1 - label of q before; all else equal
    sh=[(a,b) for a in range(-1,2) for b in range(-1,2)]
    for h,F,x in v:
        for k,G,y in v:
            # the shift is fixed by the hole that stays; for one hole it is one of the nine small ones
            shifts=sh if len(h)==1 else sorted({(h[1-i][0]-k[1-j][0],h[1-i][1]-k[1-j][1]) for i in range(2) for j in range(2)})
            for t in shifts:
                kk=[(p[0]+t[0],p[1]+t[1]) for p in k];GG={(p[0]+t[0],p[1]+t[1]) for p in G}
                for i in range(len(h)):
                    for j in range(len(kk)):
                        p,q=h[i],kk[j]
                        if not adj(p,q): continue
                        if len(h)==2 and h[1-i]!=kk[1-j]: continue
                        if len(h)==1 or True:
                            lab=1 if q in F else 0
                            if ((p in GG)!=(lab==0)): continue
                            if (F-{q})!=(GG-{p}): continue
                            T+=x*y*(1 if i==j else -1)
    return N,T,A,B,C
st=load(sys.argv[1]);tr=[]
for n,J,V,v,s in st:
    N,T,A,B,C=sums2(v);ok=[str(N),str(T),str(A),str(B)]==s[:4] and (len(s)<5 or s[4]==";".join("%d:%d"%kv for kv in sorted(C.items())))
    print("trial state n=%d J=%s V=%s: %d configurations, second computation of the sums agrees: %s"%(n,J,V,len(v),ok));assert ok
    if n==2: tr.append((N,T,A,B,C,J,V))
def e2up(t,J,V): N,T,A,B,C=t[:5];return (-T+J/2*(8*N-A+B)+V*sum(c/math.sqrt(r) for r,c in C.items()))/N
pts=[tuple(map(float,l.split())) for l in open(sys.argv[2])];G={}
for J,V,l,us,ut in pts:
    if J>0: G[(J,round(V/J,2))]=(l,us,ut)
Js=sorted({k[0] for k in G})
for (J,v),(l,us,ut) in sorted(G.items()): assert l>=2/us+2/ut and us<=ut
# lower bounds for B from the logs of program A, B or C: argument 3 = pattern with %d for the number of holes
import re,glob
def readlog(n):
    d={};text="".join(open(f).read() for f in sorted(glob.glob(sys.argv[3]%n)));assert text
    for l in text.split("\n"):
        m=re.search(r"J=([\d.]+) V=([\d.]+)(.*)",l)
        if not m: continue
        J,V=float(m[1]),float(m[2]);r=m[3];sl="SLOPE" in l
        if "lower bound for B" in r: x=float(re.search(r"for B: (\S+)",r)[1])
        elif "min B = " in r: x=float(re.search(r"min B = (\S+)",r)[1])
        else: x=min(float(re.search(r" min=(\S+)",r)[1]),float(re.search(r"skipbound=(\S+)",r)[1]))
        k=("slope" if sl else J,round(V/J,2));d[k]=min(d.get(k,1e9),x)
    return d
LB={n:readlog(n) for n in (1,2,3,4)};
for n in LB:
    assert len(LB[n])==len(pts),(n,len(LB[n]));print("n=%d: smallest B over the corners %.6f, smallest slope %.6f"%(n,min(x for k,x in LB[n].items() if k[0]!="slope"),min(x for k,x in LB[n].items() if k[0]=="slope")))
    assert min(LB[n].values())>(-2e-6 if n==2 else 0)
r4=lambda x:math.floor(x*1e4)/1e4
B1={k:r4(x) for k,x in LB[1].items()};B3={J:tuple(r4(LB[3][(J,v)]) for v in (.36,.46)) for J in Js};B4={J:tuple(r4(LB[4][(J,v)]) for v in (.36,.46)) for J in Js}
# scales: integers a_0 (even), a_{k+1}=ceil(1.5 a_k) <= q a_k with q=1.5+1/(2 a_0); a_{k+1}-a_k >= a_k/2; the cut of a pair: integer D=floor(d a)
pi=math.pi;allok=True;Q=lambda a0:1.5+.5/a0;OM=lambda a0:4*pi**2*Q(a0)**2
def tau(a,d,V,b1,eps):
    D=d*a;l=16/17*(a/4-D-4);s=(pi/(D-1))**2/(2*b1+V/(2*D));return pi**2/(2*l*l)+s*eps,s
cells=[(Js[i],Js[i+1]) for i in range(len(Js)-1)]+[(Js[-1],None)]
for J0,J1 in cells:
    Vm=.36*J0;c=[(J,v) for J in ((J0,J1) if J1 else (J0,)) for v in (.36,.46)]
    b1=min(B1[(J,v)] for J,v in c);b3=min(min(B3[J]) for J,v in c);b4=min(min(B4[J]) for J,v in c)
    if J1: eps,w=min((max(e2up(t,J,v*J)-(3.5*J+v*J-2*G[(J,v)][0]) for J,v in c),t[5]) for t in tr)
    else: eps,w=2*max(G[(J0,v)][0] for v in (.36,.46)),"static pair"
    best=None
    for a0 in range(40,1200,2):
        for d in (.02,.03,.04,.05,.06,.08,.1,.12):
            D=math.floor(d*a0);q=Q(a0);om=OM(a0)
            if D<4 or (pi/D)**2>Vm/(2*D) or 2*D>=a0 or a0/4-d*a0-4<=1: continue
            eta=om/(a0*Vm)
            if eta>=.9: continue
            b0=q*a0;I1=1/b0+2/(b0+3)+1/(b0+6);L1=min(b4,b1+b3,2*b1,(1-eta)*Vm*I1);R1=2*eps
            I3=1/q**2+2/(q*q+q)+1/(q*q+2*q);t,s=tau(a0,d,Vm,b1,eps);L3=(1-eta)*Vm*I3/a0;R3=2*t
            m=min(L1/R1,L3/R3)
            if s<1 and (best is None or m>best[0]): best=(m,a0,d,eta,L1,R1,L3,R3)
    m,a0,d,eta,L1,R1,L3,R3=best;a=a0;q=Q(a0);om=OM(a0)
    while not (1-om/(a*Vm))*Vm/(q*a)>1.05*2*tau(a,d,Vm,b1,eps)[0]: a+=4
    ok=m>1 and 2*b1>eps;allok&=ok
    print("cell J in [%g,%s]: V>=%.2f beta1>=%.4f beta3>=%.4f beta4>=%.4f epsbar=%.5f (trial %s) | a0=%d D=floor(%.2f a) eta=%.3f | C1 %.4f > %.4f | C3 %.5f > %.5f | C4 from a=%d, L>=%d | %s"%(J0,J1 or "inf",Vm,b1,b3,b4,eps,w,a0,d,eta,L1,R1,L3,R3,a,math.ceil(4*q*a),"OK" if ok else "FAIL"))
    print("    binding 2E1-E0-E2 >= %.4f   charge gap E3+E1-2E2 >= %.4f"%(2*b1-eps,b1+min(b1,b3)-2*eps))
print("ALL CONDITIONS HOLD" if allok else "NOT ALL")

# Third script: coverage and verdicts, in exact rational arithmetic. python3 -I check.py j d0 d1 FILES   (one face log and all tree logs of one j)
import sys
from fractions import Fraction as F
j,d0,d1=(F(x) for x in sys.argv[1:4]); files=sys.argv[4:]; PIL=F(314159265358979,10**14)
parts={}; face=False; tot=[0]*7; mM=None; mB=None; wmin=1; allp=None; roots=set()
def die(s): print("RESULT REFUSED",s); sys.exit(1)
for f in files:
    L=open(f).read().split('\n'); L=[x for x in L if x]
    if not L or not L[0].startswith('R '): die(f+" no header")
    h=L[0].split(); mode,part,n=h[1],int(h[11]),int(h[13]); ym,Tm,mm=float(h[15]),float(h[17]),float(h[9])
    if (F(h[3]),F(h[5]),F(h[7]))!=(j,d0,d1) or h[19]!='0': die(f+" other parameters or damaged program")
    if F(ym)<2/PIL**2*j/d0 or F(Tm)<j/(4*d0): die(f+" root box too small")
    roots.add((ym,Tm,mm))
    if not L[-1].startswith('END'): die(f+" not finished")
    k=1; lp=n.bit_length()-1
    if 1<<lp!=n: die("parts")
    R=(mm,ym,Tm); st=[((part,lp),(0,0),(0,0))]
    while st:
        if k>=len(L)-1: die(f+" leaves missing")
        b=st.pop(); w=L[k].split(); k+=1
        if w[0]=='S':
            s=int(w[1]); i,a=b[s]; lo=list(b); hi=list(b); lo[s]=(2*i,a+1); hi[s]=(2*i+1,a+1); st+= [tuple(hi),tuple(lo)]; continue
        if w[0]!='L' or len(w)!=8: die(f+" line "+str(k))
        r=int(w[1]); dl,dh,Kl,Kh,Ml,Bh=(F(float(x)) for x in w[2:]); lo=[R[q]*(b[q][0]/2**b[q][1]) for q in range(3)]
        el,eh=max(dl,d0),min(dh,d1); ok={1:dh<d0,2:dl>d1,3:Kl>2*eh/j,4:b[1][0]>0 and Kh<2*el/j,5:F(lo[2])>j/(4*el),6:Ml>0 and Bh<0}.get(r,False)
        if not ok or (mode=='face' and r!=2): die(f+" verdict wrong, line "+str(k))
        tot[r]+=1
        if r==6: mM=Ml if mM is None else min(mM,Ml); mB=Bh if mB is None else max(mB,Bh)
        wmin=min([wmin]+[R[q]/2**b[q][1] for q in range(3)])
    if k!=len(L)-1: die(f+" too many lines")
    if mode=='face': face=True
    else:
        if part in parts or (allp not in (None,n)): die("part twice")
        allp=n; parts[part]=1
if not face or allp is None or sorted(parts)!=list(range(allp)): die("parts or face missing")
if len(roots)!=1: die("different roots")
print(f"RESULT OK j={float(j)} doping [{float(d0)},{float(d1)}], every 0<T<=J/4: {allp} parts and the face; leaves: low {tot[1]} high {tot[2]} K> {tot[3]} K< {tot[4]} T>J/4 {tot[5]} certified {tot[6]}; reserves tau M >= {float(mM):.2e}, tau B <= {float(mB):.2e}; smallest edge {wmin:.1e}")

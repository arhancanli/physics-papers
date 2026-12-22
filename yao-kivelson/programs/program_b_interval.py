"""Program B over an interval: exact bounds at x=k/20, then concavity of the energies in x (minimum of linear functions).
On [x_i,x_{i+1}]: e_P(x) >= chord of its lower bounds; e_0(x) <= line through (x_{i-1}, lower) and (x_i, upper) extended to the right,
or through (x_{i+2}, lower) and (x_{i+1}, upper) extended to the left (either is valid; the better one is used at both ends together)."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, json
from fractions import Fraction as Fr
import program_b as b
DATA=os.path.dirname(os.path.abspath(__file__))+"/data/"
C=lambda i,j,up:b.cart(i+1/3,j+1/3) if up else b.cart(i+2/3,j+2/3)
PATS={"corner":(2,[C(0,0,1)],None),"centre":(2,[C(0,0,0)],None),"twocorners":(2,[C(0,0,1),C(1,0,1)],None),"vortex":(3,[],b.cart(1,.5))}
def point(k,den,m):       # energies per triangle: e = -(3/2) avg|y| (J=1)
    M=Fr(17321,10000)*den+k; f=Fr(-3,2)*M/den; out={}
    mu=b.moments(1,[],None,k,den,m); out["low_trace0"]=0
    _,lo,_=b.poly_bound(mu,M,-1); _,up,_=b.poly_bound(mu,M,1); out["e0_up"]=f*lo; out["e0_low"]=f*up
    for n,(s,fl,cut) in PATS.items(): _,u,_=b.poly_bound(b.moments(s,fl,cut,k,den,m),M,1); out[n]=f*u
    return {n:[int(v.numerator),int(v.denominator)] if isinstance(v,Fr) else v for n,v in out.items()}
if sys.argv[1]=="point":
    m=int(sys.argv[2])
    for k in map(int,sys.argv[3:]): json.dump(point(k,20,m),open(DATA+"b_point_%d.json"%k,"w")); print(k,flush=True)
else:
    K0,K1=int(sys.argv[2]),int(sys.argv[3]); D={}
    for k in range(K0-1,K1+2): D[k]={n:Fr(*v) for n,v in json.load(open(DATA+"b_point_%d.json"%k)).items() if isinstance(v,list)}
    for n,(s,_,_) in PATS.items():
        r=[]
        for k in range(K0,K1):
            u,l=(lambda i:D[i]["e0_up"]),(lambda i:D[i]["e0_low"])
            right=(u(k),2*u(k)-l(k-1)); left=(2*u(k+1)-l(k+2),u(k+1))
            r.append(max(min(D[k][n]-e[0],D[k+1][n]-e[1]) for e in (right,left))*s*s)
        print("%-11s eps_P >= %.5f for all x in [%.2f,%.2f]; pieces: %s"%(n,float(min(r)),K0/20,K1/20," ".join("%.4f"%float(z) for z in r)))

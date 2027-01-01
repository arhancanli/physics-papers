"""K and S of two iron arsenides from open figures (points.csv), same T/T_c. K0 = lowest plotted shift. k1: K0 taken as the zero; k2: K0 taken as S(T->0), because K = S at T -> 0."""
import csv,os,numpy as np
from window import Yinv,ys,TAB,W
P={}
for r in csv.reader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'points.csv'))):
    if r and r[0][0]!='#': P.setdefault(r[0],[]).append(tuple(map(float,r[1:])))
def ent(T,G,g): I=np.concatenate([[0],np.cumsum(np.diff(T)*.5*(G[1:]+G[:-1]))]); return lambda t: np.interp(t,T,I)/(g*t)
T,D,_=np.array(P['cp_ba']).T; Sb=ent(T,D+50,50.); T,C,_=np.array(P['cp_na']).T; Sn=ent(np.r_[0,T],np.r_[C[0],C],10.1)
SETS=[('Ba H||c','k_ba_c',36.4,38.,Sb,.305,.024),('Ba H||a','k_ba_a',37.6,38.,Sb,.390,.024),('Na H||c','k_na',18.,19.5,Sn,.01855,.149)]
def table():
    out=[]
    for name,key,Tc,T0,S,Kn,s0 in SETS:
        q=sorted(P[key]); K0=q[0][1] if 'Ba' in name else 0.; dr=Kn-K0
        for t,k,e in q:
            if .28<t/Tc<.97: k1=(k-K0)/dr; s=float(S(t/Tc*T0)); out.append((name,t/Tc,k1,s0+(1-s0)*k1,1.5*e/dr,s,float(Yinv(s)),(Kn-k)/(1-float(Yinv(s))),(Kn-k)/(1-s),e))
    return out
if __name__=='__main__':
    print("entropy balance just above T_c (must be 1): Ba %.3f, Na %.3f"%(Sb(38.),Sn(21.5)))
    t=table()
    for r in t: print("%s t %.2f K(k1) %.2f K(k2) %.2f +- %.2f S %.2f Y(S) %.2f"%r[:7])
    for nm in ('Ba H||c','Ba H||a','Na H||c'):
        q=[r for r in t if r[0]==nm]; a=[r for r in q if .5<r[1]<.85]; print("%s: k1 above S by more than its error: %d, below Y(S): %d; k2 above %d, below %d of %d | spin part of the normal shift from points .5 < t < .85: between %.4f and %.4f per cent (means of the two sides)"%(nm,sum(r[2]-r[4]>r[5] for r in q),sum(r[2]+r[4]<r[6] for r in q),sum(r[3]-r[4]>r[5] for r in q),sum(r[3]+r[4]<r[6] for r in q),len(q),np.mean([r[7] for r in a]),np.mean([r[8] for r in a])))
    up=lambda r,i,R: r[i]-r[4]>W(r[5],R); lo=lambda r,i,R: r[i]+r[4]<W(r[6],R)
    print("all sets, k2, R = 1: %d points, above %d, below %d"%(len(t),sum(up(r,3,1.) for r in t),sum(lo(r,3,1.) for r in t)))
    for r in t:
        if up(r,3,1.): print("above by more than its error: %s t %.3f K %.3f S %.3f distance %.3f = %.1f errors"%(r[0],r[1],r[3],r[5],r[3]-r[5],(r[3]-r[5])/r[4]))
    n=[r for r in t if r[0]=='Na H||c']
    for R in (.5,.6,.7,.8,1.,1.25,1.5,2.,2.5,3.): print("R %.2f: k2, all sets: above %d, below %d of %d | Na, k1 (published zero): outside %d of %d"%(R,sum(up(r,3,R) for r in t),sum(lo(r,3,R) for r in t),len(t),sum(up(r,2,R) or lo(r,2,R) for r in n),len(n)))
    for nm in ('Ba H||c','Ba H||a','Na H||c'):
        a=[r for r in t if r[0]==nm and .5<r[1]<.85]; print("%s: bounds of the spin part from single points: lower %.4f to %.4f, upper %.4f to %.4f"%(nm,min(r[7] for r in a),max(r[7] for r in a),min(r[8] for r in a),max(r[8] for r in a)))

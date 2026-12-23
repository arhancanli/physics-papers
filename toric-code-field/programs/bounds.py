# Program 1, last step: from the exact integers printed by flow1 to rigorous bounds, in rational arithmetic (Certificate 1 of the paper).
# The odd system is solved at the energy E + a, where E is the enclosed ground energy, so the error of the energy is the same d.
import sys
from fractions import Fraction as Q
def dec(x,k,up): # decimal with k digits, rounded outwards
    v=x*10**k; m=-((-v.numerator)//v.denominator) if up else v.numerator//v.denominator; s='-' if m<0 else ''; m=abs(m); return f"{s}{m//10**k}.{m%10**k:0{k}d}"
def bounds(f):
    D,S,T,N=f['D'],2**f['S'],2**f['T'],f['N']; u=Q(1,D*T*S)
    E=Q(f['E'],D*T); R=max(f['R'],1)*u; q=Q(f['q'],D*T*2**f['SW']); W=Q(f['W'],2**f['SW']); l1=Q(f['l1'],S); S2=Q(f['S2'],S*S); F=Q(f['F'],D*S)
    if f['wmin']<=0 or q<=0 or f['phimin']<0: return None,'weight or trial vector not positive'
    d=max((abs(F-E)+l1*R)/S2, abs(F-E)+R/q*f['nb']*W); q2=q-d*W            # |E_0 - E| <= d
    if q2<=0: return None,'energy enclosure too wide'
    eta=(R+d*Q(f['phimax'],S))/q2*W; dn=2*eta*l1+N*eta*eta; W1=Q(f['W1'],2**f['SW']); q1=Q(f['q1'],D*T*2**f['SW'])-d*W1
    if q1<=0 or f['wmin1']<=0 or f['ximin']<0: return None,'odd weight not positive, the shift a is not below the odd level'
    e1=(f['R1']*u+f['NO']*eta+d*Q(f['ximax'],S))/q1*W1; en=eta*Q(f['xl1'],S)+e1*l1+N*eta*e1; sw=Q(f['S2w'],S*S)
    if sw<=dn or S2<=dn: return None,'residual too large'
    return dict(E=E,d=d,f0=2*(Q(f['T0'],S*S)+en)/(S2-dn),f1=2*(Q(f['T1'],S*S)+en)/(sw-dn)),''
for L in sys.stdin:
    w=L.split()
    if w and w[0]=='GEOMETRY': print(f"P1 {w[1]} NOT CERTIFIED: geometry, 2 x {w[3]} bonds + {w[5]} outer neighbours is not 4 x {w[7]}",flush=True); continue
    if not w or w[0]!='FACT1': continue
    f={k:int(v) for k,v in zip(w[2::2],w[3::2])}; a=Q(f['AS'],f['D']*2**f['T']); g=Q(f['G'],f['D']); o,why=bounds(f); h=f"P1 {w[1]} a={dec(a,4,False)}"
    if o is None: print(h,'NOT CERTIFIED:',why,flush=True); continue
    print(f"{h} E0 {float(o['E']):.9f} +- {float(o['d']):.1e} flow<= {dec(o['f0'],9,True)} flowcut<= {dec(o['f1'],9,True)}",f"BELOW 1, gap 2a/J >= {dec(2*a/g,6,False)}" if o['f1']<1 else 'NOT BELOW 1',flush=True)

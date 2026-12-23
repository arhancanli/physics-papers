# Program 1, last step: from the exact integers printed by prog1 to rigorous bounds, in rational arithmetic (Section 6).
import sys
from fractions import Fraction as Q
def dec(x,k,up): # decimal with k digits, rounded outwards
    v=x*10**k; m=-((-v.numerator)//v.denominator) if up else v.numerator//v.denominator; s='-' if m<0 else ''; m=abs(m); return f"{s}{m//10**k}.{m%10**k:0{k}d}"
def bounds(L):
    w=L.split(); nm=w[1]
    f=dict(zip(w[2::2],w[3::2])); f={k:int(v) for k,v in f.items()}; D,S,T,N=f['D'],2**f['S'],2**f['T'],f['N']; g=Q(f['G'],D); u=Q(1,D*T*S)
    E=Q(f['E'],D*T); R=max(f['R'],1)*u; q=Q(f['q'],D*T*2**f['SW']); W=Q(f['W'],2**f['SW']); l1=Q(f['l1'],S); S2=Q(f['S2'],S*S); F=Q(f['F'],D*S)
    if f['wmin']<=0 or q<=0 or f['phimin']<0: return nm,None,'weight or trial vector not positive'
    eps=R/q; d=max((abs(F-E)+l1*R)/S2, abs(F-E)+eps*f['nb']*W); q2=q-d*W            # |E_0 - E| <= d
    if q2<=0: return nm,None,'energy enclosure too wide'
    eta=(R+d*Q(f['phimax'],S))/q2*W; dn=2*eta*l1+N*eta*eta; o={'g':g,'E':E,'d':d,'eta':eta}
    if S2<=dn: return nm,None,'residual too large'
    sz=Q(f['Sz'],S*S); o['X']=1-2*max(Q(0),sz-dn)/(S2+dn); o['P']=[max(Q(0),Q(v,S*S)-dn)/(S2+dn) for k,v in f.items() if k[0]=='G' and '_' in k]
    if 'T0' in f:
        W1=Q(f['W1'],2**f['SW']); q1=Q(f['q1'],D*T*2**f['SW'])-d*W1
        if q1<=0 or f['wmin1']<=0 or f['ximin']<0: return nm,None,'odd weight not positive'
        e1=(f['R1']*u+f['NO']*eta+d*Q(f['ximax'],S))/q1*W1; en=eta*Q(f['xl1'],S)+e1*l1+N*eta*e1; sw=Q(f['S2w'],S*S)
        if sw<=dn: return nm,None,'residual too large'
        o['f0']=2*(Q(f['T0'],S*S)+en)/(S2-dn); o['f1']=2*(Q(f['T1'],S*S)+en)/(sw-dn)
    return nm,o,''
if __name__=='__main__':
    for L in sys.stdin:
        if not L.startswith('FACT1'): continue
        nm,o,why=bounds(L)
        if o is None: print(f"P1 {nm} NOT CERTIFIED: {why}"); continue
        s=f"P1 {nm} E0 {float(o['E']):.9f} +- {float(o['d']):.1e} X<= {dec(o['X'],9,True)} "+' '.join(f"G>= {dec(p,9,False)}" for p in o['P'])
        if 'f0' in o: s+=f" flow<= {dec(o['f0'],9,True)} flowcut<= {dec(o['f1'],9,True)}"
        print(s)

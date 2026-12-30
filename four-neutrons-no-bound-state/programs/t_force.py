# Test. The force with the magnetic moment term: first program (flint balls), second program (mpmath intervals, value and derivatives) and the floating point module that reproduces the published phases and a=-18.487 fm
import sys,os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); os.environ['MAG']='1'
import p1_pair_count as A, p2_pair_count as B, p1_force as F, numpy as np; from flint import arb; from mpmath import iv, mp
w1=w2=w3=0; k0=0
for nm,(S,J,ls) in list(A.CHAN.items())+[('3P1',(1,1,[1])),('1G4',(0,4,[4]))]:
    for r in (.004,.03,.11,.4,.58,.6,1.,2.3,7.,31.):
        for i in range(len(ls)):
            for j in range(len(ls)):
                a=A.Vm(S,J,ls,A.radials(S,arb(r)))[i][j]; b=B.pot(S,J,ls,B.J2(iv.mpf(r),iv.mpf(1),iv.mpf(0)))[i][j]; f=F.V(S,ls[i],ls[j],J,r,True); f0=F.V(S,ls[i],ls[j],J,r,False); s=abs(f)+1e-12; m=float(b.v.mid)
                w1=max(w1,abs(float(a.mid())-m)/(abs(m)+1e-30)); w2=max(w2,abs(f-m)/s); k0=max(k0,abs(f-f0)/s)
                h=mp.mpf('1e-4')*r; g=lambda t:B.pot(S,J,ls,B.J2(iv.mpf(t),iv.mpf(1),iv.mpf(0)))[i][j]; mp.dps=25; up,dn=g(mp.mpf(r)+h),g(mp.mpf(r)-h); d1=(mp.mpf(up.v.mid)-mp.mpf(dn.v.mid))/(2*h); d2=(mp.mpf(up.d.mid)-mp.mpf(dn.d.mid))/(2*h); w3=max(w3,abs(float(d1-b.d.mid))/(abs(float(b.d.mid))+s/r),abs(float(d2-b.e.mid))/(abs(float(b.e.mid))+s/r**2))
print('first against second program %.1e, floating module against second %.1e, derivatives (difference quotients) %.1e, largest share of the magnetic term %.2f'%(w1,w2,w3,k0)); print('RESULT','OK' if w1<1e-12 and w2<1e-6 and w3<1e-4 else 'FAIL')

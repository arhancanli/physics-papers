#!/usr/bin/env python3
"""usage: compare.py OUTFOLDER.  Reads the logs of the three programs and tests the numbers of the paper in rational arithmetic."""
import sys, re
from fractions import Fraction as F
O=sys.argv[1]; rd=lambda n: open(O+'/'+n).read(); ok=True
CLAIM={2:('0.17913617700414','0.17913617700417'),1:('0.67783290402185','0.67783290402293')}
def inside(lo,hi,I): return F(I[0])<lo<hi<F(I[1])
def test(name,x):
    global ok; ok&=bool(x); print(("ok      " if x else "FAIL    ")+name)
def ball(t): m=re.match(r'\[([0-9.]+) \+/- ([0-9.e+-]+)\]',t); return F(m[1])-F(m[2]),F(m[1])+F(m[2])
B={}; W={}
for l in (2,1):
    rows=re.findall(r'^N= *(\d+) +([0-9.]+) < c < ([0-9.]+) +\|r\|\^2 in \[([0-9.e+-]+),',rd('exact_%d.log'%l),re.M); n,lo,hi,r2=rows[-1]; lo,hi=F(lo),F(hi); B[l]=(lo,hi); W[l]=[(int(a),float(F(c)-F(b))) for a,b,c,d in rows]
    t=rd('arb_%d.log'%l); al=ball(re.search(r'^lower (\[.*?\])',t,re.M)[1]); au=ball(re.search(r'upper (\[.*?\])',t)[1])
    test('sector %d: program 1, %s functions, inside the interval of the paper'%(l,n),n=='32' and inside(lo,hi,CLAIM[l]))
    test('sector %d: program 2 inside the interval of the paper'%l,'N=32 ' in t and inside(al[0],au[1],CLAIM[l]))
    test('sector %d: the two programs agree to 2e-17'%l,abs(al[0]-lo)<F('2e-17') and abs(au[1]-hi)<F('2e-17'))
    T=re.findall(r'^N= *(\d+) lower ([0-9.]+) +\|r\|\^2 > ([0-9.e+-]+) .*?, ([0-9.e+-]+) \(all',rd('third_%d.log'%l),re.M); R={int(a):(F(b),F(d)) for a,b,c,d in rows}
    test('sector %d: program 3, lower bounds agree to 2e-17 (%d values)'%(l,len(T)),len(T)>=7 and all(abs(F(b)-R[int(a)][0])<F('2e-17') for a,b,_,_ in T))
    test('sector %d: program 3, residual by Parseval agrees to 4 digits'%l,all(abs(F(d)/R[int(a)][1]-1)<F('2e-4') for a,_,_,d in T))
    c=CLAIM[l]; e=F(c[1])-F(c[0])
    print('CONTROL sector %d, interval moved by its own width: %s'%(l,'ACCEPTED' if inside(lo,hi,(F(c[0])+e,F(c[1])+e)) else 'refused'))
q=(F(CLAIM[1][0])*2/3/F(CLAIM[2][1]),F(CLAIM[1][1])*2/3/F(CLAIM[2][0]))
print('lambda/(eta c_v) between %.14f and %.14f'%(q[0],q[1])); test('2.52259822799 < lambda/(eta c_v) < 2.52259822801',F('2.52259822799')<q[0]<q[1]<F('2.52259822801'))
# ratio to the first approximation: pi between two decimals, squares compared
P=(F('3.14159265358979323'),F('3.14159265358979324'))
for l,f,a,b in ((2,F(16,5),'1.0160339416557','1.0160339416563'),(1,F(64,75),'1.0252181683218','1.0252181683251')):
    test('sector %d: %s < ratio to the first approximation < %s'%(l,a,b),F(a)**2<(F(CLAIM[l][0])*f)**2*P[0] and (F(CLAIM[l][1])*f)**2*P[1]<F(b)**2)
# published factors (E. L. Tipton, thesis, University of Missouri 2008, equations (2.101) and (2.100); not proven there)
for l,f,a in ((2,F(16,5),'1.016033941655962253954579'),(1,F(64,75),'1.025218168323452315275525')):
    test('sector %d: the published factor %s lies inside the interval of the paper'%(l,a),(F(CLAIM[l][0])*f)**2*P[1]<F(a)**2<(F(CLAIM[l][1])*f)**2*P[0])
for l in (2,1): print('FIGURE sector %d '%l+' '.join('(%d,%.3e)'%x for x in W[l]))
print('RESULT ok' if ok else 'RESULT FAILED')

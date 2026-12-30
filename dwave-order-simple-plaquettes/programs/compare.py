"""Compares the tables of the two programs for two squares (outputs of square_a.py table and of square_b.py with H=0): D, X, e44, e22, e24 at 20 values of U and both links.
usage: compare.py FOLDER_WITH_LOGS"""
import glob, re, sys
from fractions import Fraction
O=sys.argv[1]; A={}; B={}
for l in open(O+'/a_table.log'):
    m=re.match(r'CERT U=(\S+)\s+(\S+)',l)
    if m: A[round(float(Fraction(m.group(1))),6),m.group(2)]=[float(re.search(r'(?: |\()'+re.escape(k)+r'=(\S+)',l).group(1)) for k in ('D','-X','-e44','-e22','-e24')]
for f in glob.glob(O+'/b_table_*.log')+glob.glob(O+'/b_point_*.log'):
    for l in open(f):
        m=re.match(r'U=(\S+) (\S+)',l)
        if m: g=[float(re.search(' '+k+r'=(-?[\d.]+)',l).group(1)) for k in ('D','X','e44','e22','e42')]; B[round(float(m.group(1)),6),m.group(2)]=[g[0]]+[-x for x in g[1:]]
C=sorted(set(A)&set(B)); w=max(abs(a-b)/max(1,abs(a)) for c in C for a,b in zip(A[c],B[c]))
print('%d rows of program 1, %d of program 2, %d in common, largest difference %.1e'%(len(A),len(B),len(C),w))
need={(u,k) for u in (.1,.5,1.,1.5,2.,2.5,2.6,3.,3.5,4.,4.5,4.58) for k in ('parallel','plane')}      # the rows of Table 1
print('RESULT TABLES AGREE' if len(C)==40 and need<=set(C) and w<2e-7 else 'RESULT FAILED')

# Reader of curves.csv.
import os
H=os.path.dirname(os.path.abspath(__file__)); D={}
for l in open(H+'/curves.csv'):
    if l[0]!='#': n,t,y,s=l.strip().split(';'); D.setdefault(n,[]).append((float(t),float(y)))

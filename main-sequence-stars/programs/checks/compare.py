#!/usr/bin/env python3
"""Do the programs find the same stars?  compare.py FOLDER-OF-CELL-FILES(A, box 1e-8) LOG-OF-SINGLES(B) LOGS-OF-C...
A: polynomial in the mass and error; B: centre of a box of half width 1e-8 with exactly one star; C: number with error below 1e-28."""
import sys,glob,re
C=[]
for f in glob.glob(sys.argv[1]+'/seq_*.txt'):
    for l in open(f):
        w=l.split()
        if w[0]=='CELL': c={'M':float(w[1]),'t':float(w[2])}; C.append(c)
        else: c[w[0]]=[float(x) for x in w[1:]]
N=('lnPc','lnTc','lnR','lnL')
def at(M,names):
    c=min((c for c in C if abs(M-c['M'])<=c['t']),key=lambda c:c[names[-1]][0]); m=(M-c['M'])/c['t']; return [(sum(a*m**j for j,a in enumerate(c[k][1:])),c[k][0]*1.001+1e-14) for k in names]
n=bad=0; big=0.
for l in open(sys.argv[2]):
    if not l.startswith('M='): continue
    M=float(l[2:].split()[0]); u=list(map(float,l.split(' u ')[1].split()[:4])); n+=1; ok='RESULT True' in l
    for (v,e),b in zip(at(M,N),u): big=max(big,abs(v-b)); ok=ok and abs(v-b)+e<0.999e-8
    bad+=not ok
    if not ok: print('NOT THE SAME',l[:80])
print('B: %d masses, the star of A lies in the box of B at %d; largest difference of the centres %.1e'%(n,n-bad,big)); m=0; big=bk=0.
for f in sys.argv[3:]:
    t=open(f).read()
    if 'RESULT True' not in t: print('NOT TRUE',f); bad+=1; continue
    g=lambda p:float(re.search(p,t,re.M).group(1)); M=g(r'^M=\[?([-+0-9.e]+)'); k=g(r'^k=dlnL/dlnM \[(\S+)'); A=at(M,N); m+=1
    for (v,e),nm in zip(A,N): x=g('^'+nm+r'\s*\[(\S+)'); big=max(big,abs(v-x)); ok=abs(v-x)<=e+1e-14; bad+=not ok; ok or print('OUTSIDE',f,nm,v,x,e)
    (v,e),=at(M,('dlnL',)); bk=max(bk,abs(v*M-k)); ok=abs(v*M-k)<=e*M+1e-12; bad+=not ok; ok or print('OUTSIDE',f,'k',v*M,k,e)
print('C: %d masses, all numbers inside the enclosures of A; largest difference in the logarithms %.1e, in k %.1e'%(m,big,bk)); print('RESULT',bad==0 and n>0,'compare')
sys.exit(bad!=0)

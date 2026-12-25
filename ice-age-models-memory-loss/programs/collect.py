# Reads the logs and writes numbers.tex (all numbers and tables of the paper that come from the programs). usage: collect.py LOGDIR OUT.tex
import sys, re, glob, math
L,out=sys.argv[1],sys.argv[2]; rd=lambda f: open(L+'/'+f).read(); N={}
fl=lambda x,d=1: math.floor(x*10**d+1e-9)/10**d; ce=lambda x,d=1: math.ceil(x*10**d-1e-9)/10**d
win=lambda f: [tuple(sorted(map(float,m))) for m in re.findall(r'onset \[([-\d.]+),([-\d.]+)\]',rd(f))]
def union(*W): n={len(w) for w in W}; assert len(n)==1,n; return [(min(w[i][0] for w in W),max(w[i][1] for w in W)) for i in range(n.pop())]
for f in ('relay1_trap.log','relay2_trap.log'): assert 'RESULT trap PASS, 19 onsets' in rd(f)
a,b=win('relay1_trap.log'),win('relay2_trap.log'); assert all(x[0]<=y[1] and y[0]<=x[1] for x,y in zip(a,b)); osc=[w for w in union(a,b) if w[0]<1000]; assert len(osc)==14
P=[win(f.split('/')[-1]) for f in sorted(glob.glob(L+'/paced2_[0-9]*.log'))]; cnt=[re.search(r'RESULT PASS cells ok (\d+) bad 0',open(f).read()) for f in sorted(glob.glob(L+'/paced2_[0-9]*.log'))]; assert all(cnt)
c=win('paced1.log'); assert 'RESULT PASS' in rd('paced1.log'); d=union(*P); assert len(P)==16 and len(c)==13; pac=union(c,d); cells=sum(int(x.group(1)) for x in cnt)
print('oscillator windows',[(fl(x),ce(y)) for x,y in osc]); print('paced windows',[(fl(x),ce(y)) for x,y in pac],'parts of program 2:',len(P),'cells',cells)
def tab(w,n):
    s='\\begin{tabular}{@{}'+'c'*n+'@{}}\\toprule\n'
    for i in range(0,len(w),n): r=['%.1f--%.1f'%(fl(x),ce(y)) for x,y in w[i:i+n]]; s+=' & '.join(r+['']*(n-len(r)))+'\\\\\n'
    return s+'\\bottomrule\\end{tabular}'
N['TabOsc']=tab(osc,5); N['TabPaced']=tab(pac,5)
B={}
for k in (1,2):
    for f in sorted(glob.glob(L+'/boxes%d_depth*.log'%k)):
        m=re.search(r'RESULT PASS all parts 64 of 64, depth (\d+), volume in the trap ([\d.]+), undecided ([\d.]+), sum [\d.]+, runs (\d+)',open(f).read()); 
        if m: B[k,int(m.group(1))]=(float(m.group(2)),float(m.group(3)),int(m.group(4)))
D=sorted({d for k,d in B if (1,d) in B and (2,d) in B}); d=D[-1]; print('depths',D,B)
s='\\begin{tabular}{@{}crrrr@{}}\\toprule\n & \\multicolumn{2}{c}{program 1} & \\multicolumn{2}{c}{program 2}\\\\\nhalvings & accepted & boxes followed & accepted & boxes followed\\\\\\midrule\n'
for q in D: s+='%d & %.4f & %d & %.4f & %d\\\\\n'%(q,fl(B[1,q][0],4),B[1,q][2],fl(B[2,q][0],4),B[2,q][2])
N['TabBox']=s+'\\bottomrule\\end{tabular}'; v=min(B[1,d][0],B[2,d][0]); N['Depth']=str(d); N['VolOne']='%.4f'%fl(B[1,d][0],4); N['VolTwo']='%.4f'%fl(B[2,d][0],4); N['VolBoth']='%.2f'%fl(v,2); N['VolBothPct']='%d'%round(100*fl(v,2)); N['UndecOne']='%.3f'%ce(B[1,d][1],3); N['UndecTwo']='%.3f'%ce(B[2,d][1],3)
z=re.search(r'centre ([\d.]+) ([\d.]+) ([\d.]+)',rd('relay1_trap.log')).groups(); assert z==re.search(r'centre ([\d.]+) ([\d.]+) ([\d.]+)',rd('relay2_trap.log')).groups(); N['ZStar']=',\\,'.join(('%f'%float(x)).rstrip('0') for x in z); N['StartAge']='2.14 million'
LR=dict(XI=959,X=866,IX=790,VIII=712,VII=621,VI=533,V=424,IV=337,III=243,II=130,I=14)
mid=lambda w: [(x+y)/2 for x,y in w]; mo,mp=mid(osc),mid(pac)
s='\\begin{tabular}{@{}lrrrrr@{}}\\toprule\n & LR04 & \\multicolumn{2}{c}{oscillator model} & \\multicolumn{2}{c}{paced model}\\\\\ntermination & age & nearest onset & Diff. & nearest onset & Diff.\\\\\\midrule\n'
for r,t in LR.items():
    c=[]
    for m,nm in ((mo,'Osc'),(mp,'Pac')):
        x=min(m,key=lambda u:abs(u-t)); e=x-t; c+=['%.1f'%x,('$\\mathbf{%+.1f}$' if abs(e)>20 else '$%+.1f$')%e]
        if abs(e)>20: N['Miss'+nm+r]='%d'%round(abs(e))
    s+='%s & %d & %s\\\\\n'%(r,t,' & '.join(c))
N['TabDates']=s+'\\bottomrule\\end{tabular}'
for m,nm in ((mo,'Osc'),(mp,'Pac')):
    e=[x for x in m if min(abs(x-t) for t in LR.values())>20]; N['Extra'+nm]=', '.join('$%.1f$'%x for x in e); print(nm,'no termination within 20 kyr:',[round(x,1) for x in e],'largest difference of the others %.1f'%max(min(abs(x-t) for t in LR.values()) for x in m if x not in e)); N['Max'+nm]='%.1f'%ce(max(min(abs(x-t) for t in LR.values()) for x in m if x not in e))
open(out,'w').write('% written by programs/collect.py from the logs\n'+''.join('\\newcommand{\\%s}{%s}\n'%kv for kv in N.items())); print('RESULT collect PASS, depth',d,'volumes',N['VolOne'],N['VolTwo'])

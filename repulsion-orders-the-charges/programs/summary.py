# summary.py BOXES OUT... : every box of the list present and OK in every output; smallest gap and order, where; RESULT line
import sys
L=[l.split()[:5] for l in open(sys.argv[1]) if l.strip() and l[0]!='#']; key=lambda t:tuple(float(x) for x in t); want={key(t) for t in L}; bad=0
for f in sys.argv[2:]:
    R={}
    for l in open(f):
        a,b=l.split(' | '); t=b.split(); R[key(a.split())]=(t[0],float(t[t.index('gap')+1]),t[t.index('order')+1],float(t[t.index('s')+1]),int(t[t.index('fine')+1]))
    miss=want-set(R); F=[k for k in want&set(R) if R[k][0]!='OK']; R={k:v for k,v in R.items() if k in want and v[0]=='OK'}; no=[k for k in R if R[k][2] in('none','-1.0000')]; bad+=len(miss)+len(F)+len(no)
    print(f,'boxes',len(R),'missing',len(miss),'refused',len(F),'without order',len(no),'fine boxes',sum(v[4] for v in R.values()),'hours %.2f'%(sum(v[3] for v in R.values())/3600)); g=min(R,key=lambda k:R[k][1]); o=min((k for k in R if k not in no),key=lambda k:float(R[k][2])); print('  smallest gap',R[g][1],g,'| smallest order',R[o][2],o,F[:3],no[:3])
print('RESULT summary','OK' if not bad else 'FAILED')

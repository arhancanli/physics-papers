# designs_ROW.json -> plain text for the C programs (repr of doubles). usage: to_text.py ROW   compares with designs_ROW.txt;   to_text.py ROW write   writes it
import json,io
import os,sys;HERE=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,HERE)
from design import KS,BK
from make_designs import ROWS,Gf,TR
name=sys.argv[1];d=json.load(open(os.path.join(HERE,'designs_%s.json'%name)));s=ROWS[name];k=s['k']
o=io.StringIO();p=lambda *a:o.write(' '.join(repr(float(x)) if not isinstance(x,int) else str(x) for x in a)+'\n')
p(k['a'],k['sl'],int(k['n1']),int(k.get('Df',1600)),int(k.get('K1',120)),s['nstar'],s['mumax'],s['mu'][0],s['mu'][1],s['dm'])
p(len(TR));[p(*t) for t in TR]
p(len(KS));p(*KS);p(len(BK));[p(int(a),float(b)) for a,b in BK]
p(len(d['designs']))
for x in d['designs']:
    p(x['eta'],x['L'],x['a0max'],x['zmax'],len(x['cells']));p(*x['al']);p(*x['be'])
    for m,r in x['cells']: p(m[0],m[1],r[0],r[1])
q=os.path.join(HERE,'designs_%s.txt'%name)
if sys.argv[2:]==['write']: open(q,'w').write(o.getvalue())
print('designs_%s.txt'%name,'as expected' if open(q).read()==o.getvalue() else 'PROBLEM')

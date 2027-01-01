"""joinS.py ROWS FILE ... : reads the RESULT lines of two30s.py from the logs and says "CERTIFIED" only if for BOTH signs every sector 0..n is proved with ONE candidate (sha256) and one t; f <= 1 - (1 - t_p)/(1 + t_m)."""
import sys,re,math
rows=sys.argv[1]; got={}
for f in sys.argv[2:]:
    for l in open(f,errors='replace'):
        m=re.match(r'RESULT twosym rows (\S+) bonds (\d+) legs (\d+) sign (p|m) sectors ([\d,]+) of 0\.\.(\d+) t (-?[\d.]+) sha (\w+) PART PROVED ',l)
        if m and m[1]==rows: got.setdefault(m[4],{}).setdefault((m[8],m[7],int(m[6]),m[2],m[3]),set()).update(int(x) for x in m[5].split(','))
best={}
for s in got:
    for k,x in got[s].items():
        miss=set(range(k[2]+1))-x; print('sign',s,'candidate',k[0],'t',k[1],'bonds',k[3],'legs',k[4],'sectors proved',sorted(x),'missing',sorted(miss))
        if not miss and (s not in best or float(k[1])<float(best[s][1])): best[s]=k
if len(best)==2 and best['p'][2:]==best['m'][2:]:
    tp,tm=float(best['p'][1])+5e-7,float(best['m'][1])+5e-7; f=1-(1-tp)/(1+tm); f=math.ceil(f*1e6+1e-3)/1e6; print('RESULT joinS rows',rows,'legs',best['p'][4],'E/T in [%.6f, %.6f]'%(-tp,tm),'f <= %.6f'%f,'CERTIFIED by program TWO (all sectors, both signs)')
    if rows=='54': print('  needed: .0425 / .0430 / .0434 (T .0140 .0220 .0300), .0436 (T .0111 .0220 .0295):',' '.join('%s %s'%(x,'YES' if f<=float(x) else 'no') for x in ('.0425','.0430','.0434','.0436')))
else: print('RESULT joinS rows',rows,'NOT complete')

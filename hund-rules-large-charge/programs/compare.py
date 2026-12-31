# compares the exact logs with the floating-point logs. usage: compare.py OUTFOLDER
import sys,re,glob   # allowed for the rounding of printed numbers: 5.1e-8 in energies, 0.1 per cent in gaps
O=sys.argv[1]; T={}; bad=0; c=0
for l in open(O+'/theorem_a_float.log'):
    m=re.match(r'(\d+) ([\d.]+):([\d.]+)/([\d.]+)([+-])(?: ([\d.]+):)?',l)
    if m: T[int(m[1])]=(float(m[2]),round(float(m[3])),round(float(m[4])),0 if m[5]=='+' else 1,float(m[6]) if m[6] else None)
for f in ('theorem_a_2.log','theorem_a_3.log'):
    for l in open(O+'/'+f):
        m=re.match(r'N=(\d+) PROVED: 2S\+1=(\d+) L=(\d+) parity=(\d), E1 in \[([\d.]+),([\d.]+)\], every other level > ([\d.]+)',l)
        if m:
            e,s,L,p,x=T[int(m[1])]; ok=(s,L,p)==(int(m[2]),int(m[3]),int(m[4])) and float(m[5])<e<float(m[6])+5.1e-8 and (x is None or x>float(m[7])); c+=1
            if not ok: bad+=1; print('FAIL N=',m[1],T[int(m[1])],l[:120])
print('Theorem A: N compared',c); bad+=c!=26; c=0
H=open(O+'/two_holes.log').read()
for f in sorted(glob.glob(O+'/holes_two_*.log')):
    t=open(f).read(); n=int(re.search(r'^n (\d+)',t,re.M)[1]); r=re.search(rf'^n={n} N=(\d+) PROVED.*? L=(\d+) .*?E1 in \[([\d.]+),([\d.]+)\]; next level above \+([\d.e-]+)',H,re.M)
    L,E=min(((int(a),float(b)) for a,b in re.findall(r'M_L=(\d+), \d+ determinants: lowest E_1 = ([\d.]+)',t)),key=lambda z:(round(z[1],8),-z[0])); g=float(re.findall(r"'([\d.e+-]+)', \d+\)",t)[1])
    ok=L==int(r[2]) and float(r[3])<=E<=float(r[4]) and abs(g-float(r[5]))<3.1e-8+1e-3*g; c+=1; bad+=not ok; print('two holes n=',n,'N=',r[1],'all electrons: L =',L,'E_1 = %.9f'%E,'next level +%.4e'%g,'ok' if ok else 'FAIL')
print('RESULT ok' if not bad and c>=3 else 'FAIL')

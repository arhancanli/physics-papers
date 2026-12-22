"""Compares the logs of verify.sh with the reference logs.   usage: python3 compare_logs.py REFERENCE_DIR NEW_DIR
The verdicts must be equal: OK for a row, REFUSED for a control.  The numbers must agree to 1e-5 (relative), the bounds Gamma and Delta to 3e-4; error bounds and run times may differ."""
import os, re, sys
ref,new=sys.argv[1:3]; bad=miss=0; names=sorted(f for f in os.listdir(ref) if re.fullmatch(r'(row\d+|one\d|integral_d\d|control_\w+)_[ab]\.log',f)); f1=r'\s*\[?(-?\d+\.\d+)'
loose=[r'Gamma>='+f1,r'(\d\.\d+) < Delta <',r'< Delta <'+f1]; tight=[r'v0='+f1,r'c_Phi ='+f1,r'J0 ='+f1,r'nu0\(d=3\) ='+f1,r'Gamma0>='+f1,r'\|d0\|='+f1,r' x0='+f1,r' y0='+f1,r' w0='+f1,r' J0='+f1,r' Delta0='+f1]
verdict=lambda s:re.match(r'(RESULT \S+(?: [AB])? (?:OK|REFUSED))',s.strip().splitlines()[-1]) if s.strip() else None
for f in names:
    a=open(os.path.join(ref,f)).read(); p=os.path.join(new,f)
    if not os.path.exists(p): miss+=1; continue
    b=open(p).read(); u,v=verdict(a),verdict(b); same=bool(u and v) and u.group(1)==v.group(1) and u.group(1).endswith('REFUSED' if f.startswith('control') else 'OK')
    for l,tol in (loose,3e-4),(tight,1e-5):
        for k in l:
            x,y=[[float(t) for t in re.findall(k,s)] for s in (a,b)]; same=same and len(x)==len(y) and all(abs(i-j)<=tol*max(1,abs(i)) for i,j in zip(x,y))
    bad+=not same
    if not same: print('DIFFERENT',f)
print('%d logs compared, %d differences, %d missing'%(len(names)-miss,bad,miss)); sys.exit(1 if bad or miss or not names else 0)

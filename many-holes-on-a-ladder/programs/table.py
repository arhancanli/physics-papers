"""Reads the logs of verify.sh: compares programs, checks the controls and prints the table of the paper. usage: table.py LOGDIR"""
import sys, re, glob, os, numpy as np
from fractions import Fraction as Fr
from math import ceil
L=sys.argv[1]; bad=0; rd=lambda n:open(os.path.join(L,n)).read()
c={}
for f in sorted(glob.glob(L+'/upperc_*.log')):
    t=open(f).read(); n=os.path.basename(f)[7:-4]; x=Fr(re.search(r'c <= (-?[\d.]+) \(exact',t).group(1)); dop=Fr(re.search(r'doping ([\d/]+),',t).group(1)); ok='RESULT C PASSED' in t and 'REFUSED' not in t
    a=float(re.search(r'c <= (-?[\d.]+)',rd('uppera_'+n+'.log')).group(1)); b=float(re.search(r'c <= (-?[\d.]+)',rd('upperb_'+n+'.log')).group(1)); ok&=abs(a-float(x))<3e-5 and abs(b-float(x))<3e-5
    print('upper bound %s doping %s: c = %s exact; A %.6f B %.6f %s'%(n,dop,float(x),a,b,'ok' if ok else 'BAD')); bad+=not ok; c[n[3],dop]=x
for f in sorted(glob.glob('certs/*.npz')):
    n=os.path.basename(f)[:-4]; z=np.load(f,allow_pickle=False); eps=Fr(float(z['eps'])); d=max(Fr(repr(float(z[v]))) for v in ('d1','d2','d3') if v in z.files); ok=all('RESULT %s ALL PASSED'%q in rd('check%s_%s.log'%(q.lower(),n)) for q in 'ABC'); bad+=not ok
    s=' '.join('doping up to %s: share <= %.3f'%(x,ceil((c[p,x]-eps)/d*1000)/1000) for p,x in sorted(c) if p==n[0]) if d else 'E_L(n) - E_L(0) >= eps n for every n'
    print('%-11s eps %.7f d %-5s A, B, C passed: %s   %s'%(n,eps,float(d) if d else '-',ok,s))
for f in sorted(glob.glob(L+'/control*.log')): r='REFUSED' in open(f).read() and 'PASSED' not in open(f).read().split('RESULT')[-1]; bad+=not r; print(os.path.basename(f)[:-4],'refused, as it must be' if r else 'BAD: not refused')
for f in sorted(glob.glob(L+'/ring*.log')):
    for l in open(f):
        if l.startswith('L '):
            v=dict((a.strip(),float(b)) for a,b in re.findall(r'([A-Za-z][\w .+]*?): (-?[\d.]+)',l.split('holes')[1])); q=[v[k] for k in v if 'right' in k][0]; w=min(v[k] for k in v if 'right' not in k); Le,n_=int(l.split()[1]),int(l.split('holes')[1].split()[0]); r=q>-1e-4 and (w<-.02 or n_>2*Le-2); bad+=not r; print('ring',l.split(' right')[0],'lowest eigenvalue %.5f, lowest of the wrong variants %.3f'%(q,w),('ok' if n_<=2*Le-2 else 'ok (at most one electron: nothing left that could be wrong)') if r else 'BAD')
print('ALL AS EXPECTED' if not bad else '%d LINES ARE BAD'%bad); sys.exit(bad>0)

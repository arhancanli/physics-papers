#!/usr/bin/env python3
"""usage: check_paper.py LOGDIR : builds every table row and every machine number of the paper from the logs and looks for it in the TeX file."""
import re, sys, os, json, math
HERE=os.path.dirname(os.path.abspath(__file__))
def rd(d,n): return open(os.path.join(d,n+'.log')).read()
def sci(x,n):
    """decimal string or float -> n significant digits, TeX"""
    from decimal import Decimal, getcontext, ROUND_HALF_EVEN; getcontext().prec=80; q=Decimal(str(x)); e=q.adjusted(); v=(q.scaleb(-e)).quantize(Decimal(1).scaleb(-(n-1)),rounding=ROUND_HALF_EVEN); return '$%s\\cdot10^{%d}$'%(v,e)
def ival(lo,hi,n=9):
    from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING; a,b=Decimal(lo),Decimal(hi); e=a.adjusted(); u=Decimal(1).scaleb(-n); return '$[%s,\\,%s]\\cdot10^{%d}$'%(a.scaleb(-e).quantize(u,rounding=ROUND_FLOOR),b.scaleb(-e).quantize(u,rounding=ROUND_CEILING),e)
def dec(x,n):
    from decimal import Decimal, getcontext; getcontext().prec=80; return str(Decimal(x).quantize(Decimal(1).scaleb(-n)))
def expected(L):
    E={}; R='\\\\\n'
    E['POINTS']=R.join('$%s$ & $%s$ & $%s$ & $%s$ & %s'%(a,mu,m,dec(re_,25),sci(im,20)) for a,mu,m,re_,im in re.findall(r'^a=(\S+) mu=(\S+) l=m=(\d) Re=(\S+) Im=(\S+) W:PROVED F:PROVED',rd(L,'points'),re.M))+'\\\\'
    E['CLOUDS']=R.join('$%s$ & $%s$ & $%s$ & $%s$'%(a,dec(o,16),mu,dec(q,10)) for a,o,mu,q in re.findall(r'^a=(\S+) Om=(\S+) mu_c=(\S+) ratio=(\S+) W:True F:True no radial zero:True',rd(L,'clouds'),re.M))+'\\\\'
    D={'0.7':'3.33\\cdot10^{-10}','0.9':'1.55\\cdot10^{-8}','0.95':'4.88\\cdot10^{-8}','0.99':'1.50\\cdot10^{-7}'}; rows=[]; err=0
    for a in ('0.7','0.9','0.95','0.99','0.997'):
        p=[re.search(r'RESULT interval-%d a=.*largest rate in \[(\S+?),(\S+?)\], attained only for mu in \[(\S+?),(\S+?)\] OK'%i,rd(L,'interval-%d-%s'%(i,a))).groups() for i in (1,2)]; err=max(err,float(re.search(r'error (\S+),',rd(L,'interval-1-'+a)).group(1)))
        assert float(p[0][0])<=float(p[1][1]) and float(p[1][0])<=float(p[0][1])
        rows.append('$%s$ & %s & %s & %s & $[%s,\\,%s]$'%(a,ival(*p[0][:2]),ival(*p[1][:2]),'$%s$'%D[a] if a in D else '--',min(p[0][2],p[1][2]),max(p[0][3],p[1][3])))
        if a in D: v=D[a].replace('\\cdot10^{','e').rstrip('}'); assert '%.2e'%float(p[1][0])=='%.2e'%float(p[1][1])=='%.2e'%float(v),a
    E['MAX']=R.join(rows)+'\\\\'; e=math.floor(math.log10(err)); E['MAXERR']='$%.1f\\cdot10^{%d}$'%(math.ceil(err/10**e*10)/10,e)
    S=re.findall(r'small mass a=0.9 mu=(\S+): rate (\S+) \(certified to 1e-8 relative: True\).*= (\S+)',rd(L,'compare'))
    E['SMALL']='$\\mu$ & '+' & '.join('$%s$'%s[0] for s in S)+'\\\\\n\\midrule\n$\\Im\\omega$ & '+' & '.join('$%s\\cdot10^{%d}$'%('%.3f'%(float(s[1])/10**math.floor(math.log10(float(s[1])))),math.floor(math.log10(float(s[1])))) for s in S)+'\\\\\nquotient & '+' & '.join('$%s$'%s[2] for s in S)+'\\\\'
    P=[]
    for a,mu,z in re.findall(r'polynomial condition a=(\S+) mu=(\S+): left side.*?infinity: (.*)',rd(L,'compare')):
        q=min((complex(x.replace(' ','')) for x in re.findall(r'\((.*?)\)',z)),key=lambda x:abs(x-float(mu))); im=re.search(r'^a=%s mu=%s l=m=1 Re=\S+ Im=(\S+)'%(re.escape(a),re.escape(mu)),rd(L,'points'),re.M).group(1); assert 1e4<q.imag/float(im)<1e6
        P.append('$%s$ & $%s$ & $%.6f+%.6f\\,\\ii$ & %s'%(a,mu,q.real,q.imag,sci(im,4)))
    E['POLY']=R.join(P)+'\\\\'
    for n in ('F1','F2'):
        c,a0,a1=re.search(r'RESULT region %s: (\d+) cells .*\(a in \[(\S+?),(\S+?)\]\).* 0 violations.* OK'%n,rd(L,'region-'+n.lower())).groups(); assert float(a0)<=.5275 and float(a1)>=.995; E[n+'CELLS']=c; E[n+'A']='%.4f,\\,%.4f'%(math.ceil(float(a0)*1e4)/1e4,math.floor(float(a1)*1e4)/1e4)
    c,a0,a1,q,z0,z1=re.search(r'RESULT region O: (\d+) boxes .* a in \[(\S+?),(\S+?)\], .*quotient (\S+), threshold boxes mu/Om in \[(\S+?),(\S+?)\] OK',rd(L,'region-o')).groups(); assert float(a0)<=.1981 and float(a1)>=.9989 and float(z1)<1.05; E['OBOXES']=c; E['OQ']='$%s$'%q
    cf=json.load(open(HERE+'/data/nu_ref.json'))['cf']; E['NUREF']=R.join('$%d$ & '%i+' & '.join('$%s$'%repr(x) for x in r) for i,r in enumerate(cf))+'\\\\'
    E['NUREF']=re.sub(r'\$(-?[\d.]+)e-0?(\d+)\$',r'$\1\\cdot10^{-\2}$',E['NUREF'])
    assert [E[k].count('&') for k in ('POINTS','CLOUDS','SMALL','POLY')]==[36,24,21,9]     # no row of a log may be missing
    return E
if __name__=='__main__':
    L=sys.argv[1]; L=L if os.path.isabs(L) else os.path.join(HERE,L); T=open(HERE+'/../black-hole-bomb.tex').read(); bad=0; n=0
    for k,v in expected(L).items():
        n+=1
        if v not in T: bad+=1; print('NOT IN THE PAPER:',k,v[:300])
    lo=lambda x:(lambda t:t)(x)
    for txt,log,pat in ((r'$1.6387\ldots-1.2220\ldots\ii$','compare',r'mode \(1\.6387\d+ - 1\.2220\d+j\)'),('$\\mu=0.50837$','compare',r'mu=0\.508366'),('-2.2505\\ldots\\cdot10^{-8}','signs',r'mu=0\.449 .*Im w=-2\.2505\d*e-08'),
        ('2.4\\cdot10^{-6}$, $6.1\\cdot10^{-7}$, $-2.7\\cdot10^{-6}$ and $1.4\\cdot10^{-6}','compare',r'(?s)= 2\.41e-6.*= 6\.14e-7.*= -2\.67e-6.*= 1\.4e-6'),('better than $10^{-33}$','compare',r'(?s)difference \S+e-3[5-9].*difference \S+e-3[5-9].*difference \S+e-3[5-9]'),
        ('relative error below $10^{-15}$','compare',r'relative difference -?\S+e-1[6-9]'),('1.7227\\cdot10^{-7}','points',r'Im=0\.00000017227'),('proves them in exact arithmetic','identities',r'RESULT identities: 11 of 11 hold OK'),('it also runs \\emph{controls}','controls',r'RESULT controls: 10 of 10 as expected OK')):
        n+=1
        if txt not in T or not re.search(pat,rd(L,log)): bad+=1; print('MISMATCH:',txt,log)
    print('RESULT paper: %d blocks of numbers compared with the logs %s'%(n,'FAIL' if bad else 'OK'))

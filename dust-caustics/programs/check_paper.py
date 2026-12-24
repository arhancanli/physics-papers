# Compares the reference logs with every number of the paper that comes from them, or new logs with the reference logs.
# usage: python3 check_paper.py                    reference logs in logs/ against the text ../dust-caustics.tex (fragments.txt lists the places)
#        python3 check_paper.py control            the same with one changed number; must fail
#        python3 check_paper.py compare NEWDIR     logs of a new run against the reference logs, with a tolerance for floating-point numbers
import math, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); LOGS = os.path.join(here, 'logs')
def sci(x, d=1):
    m, e = ('%.*e' % (d, float(x))).split('e'); return '%s\\cdot10^{%d}' % (m, int(e))
def tokens(logs=LOGS):                                  # name -> text in the paper
    rd = lambda n: open(os.path.join(logs, n+'.log'), encoding='utf-8').read(); a, b, c, d = rd('program_one'), rd('program_two'), rd('numbers_main'), rd('numbers_linB'); T = {}
    assert re.search(r'^RESULT program_one eps=3 tau=0\.1 K=\(30,30\) P=\d+ r1=1\.0492: PASS r0=1\.0490 ', a, re.M) and re.search(r'^RESULT program_two 3 0\.1 30 30 \d+ 1\.0492 1\.0490 PASS$', b, re.M) and 'RESULT numbers main OK' in c and 'RESULT numbers linB OK' in d, 'a run did not pass'
    g = lambda p, s, k=1: re.search(p, s, re.M)[k]
    T['P1'] = g(r'P=(\d+) r1', a); T['P2'] = g(r'RESULT program_two \S+ \S+ \S+ \S+ (\d+)', b); T['LAM1'] = '%.2f' % float(g(r'lambda=(\S+)', a)); T['LAM2'] = '%.2f' % float(g(r'lambda (\S+)', b))
    dn = lambda x: '%.4f' % (math.floor(float(x)*1e4)/1e4); T['GM1'] = dn(g(r'gbar >= \[(\S+)', a)); T['GM2'] = dn(g(r'gbar >= (\S+)', b))
    m = re.search(r'residual \((\S+),(\S+)\)', a); T['RES1'] = sci(m[1])+',\\ '+sci(m[2]); m = re.search(r'residual (\S+) (\S+)', b); T['RES2'] = sci(m[1])+',\\ '+sci(m[2]); T['CF1'] = '%.2f' % float(g(r'rho\(M\)=(\S+)', a)); T['CF2'] = '%.2f' % float(g(r'closing factor (\S+)', b))
    T['ZX1'] = sci(g(r'errors: X (\S+)', a)); T['ZX2'] = sci(g(r'errors: X (\S+)', b)); T['DX1'] = sci(g(r'Xbar\(b\)-Xbar\(a\)=\[(\S+)', a)); T['DX2'] = sci(g(r'Xbar\(b\)-Xbar\(a\) = ([^,]+)', b)); T['J01'] = sci(g(r'Jbar>=(\S+)', a)); T['J02'] = sci(g(r'Jbar >= ([^,]+)', b))
    T['AL1'] = '%.2f' % float(g(r'alpha=([\d.]+)', a)); T['AL2'] = '%.2f' % float(g(r'alpha ([\d.]+)', b)); T['NJ1'] = sci(g(r'\|J-Jbar\|<=(\S+)', a)); T['NJ2'] = sci(g(r'\|J-Jbar\| <= (\S+)', b))
    assert float(g(r'errors: X (\S+)', a)) < 5e-41 and float(g(r'\|J-Jbar\|<=(\S+)', a)) < 1e-38 and float(g(r'\|J-Jbar\| <= (\S+)', b)) < 1e-38
    pts = lambda key: ' '.join(re.findall(r'\(\S+?\)', g('^'+re.escape(key)+r' (.*)$', c))); 
    for q in ('0.3', '0.7', '0.95', '1.04'): T['PROFILE'+q] = pts('PROFILE r='+q)
    for i, q in enumerate(('0.300', '0.700', '1.049')): T['JAC%d' % i] = pts('JACOBIAN r='+q)
    T['MAXP'] = '$%.0f$' % float(g(r'^PROFILE r=1\.04 .*max (\S+)', c)); T['TSTAR'] = '%.2f' % float(g(r'^CURVE T\*=(\S+)', c)); T['CURVE'] = ' '.join(re.findall(r'\(\S+?\)', g(r'^CURVE \S+ (.*)$', c)))
    for e in (10, 100, 1000): T['S%d' % e], T['R%d' % e] = '%.4f' % float(g(r'^LIMIT eps=%d sigma=(\S+)' % e, c)), '%.4f' % float(g(r'^LIMIT eps=%d .*r\*=(\S+)' % e, c))
    T['ROOT'] = '%.4f' % float(g(r'^LIMIT root .*: (\S+)', c)); T['FRG'] = '%.2f' % float(g(r'gradient (\S+) r', c)); T['FRR'] = '%.3f' % float(g(r'r>(\S+);', c))
    for A in (2, 10, 100, 1000): T['M%d' % A] = '%.2f' % float(g(r'^SHEET.*A=%d:(\S+)' % A, c)) if A < 100 else '%.3f' % float(g(r'^SHEET.*A=%d:(\S+)' % A, c))
    T['RATE'] = '%.2f' % float(g(r'~ (\S+)/\(T', c)); T['HARM'] = '$, $'.join('%.2f' % float(x) for x in g(r'^HARMONICS.*: (.*)$', c).split()); T['DT1'], T['DT2'] = ['%.3f' % float(x) for x in re.findall(r'^FROM-LINEAR.*difference (\S+)', c, re.M)]
    T['RAND'] = '$, $'.join('%.1f' % float(x) for x in g(r'^RANDOM.*t= (.*)$', c).split()); T['ILL'] = '$, $'.join('%.3g' % float(x) for x in g(r'^ILLPOSED.*?: (.*) exponent', c).split())
    L = dict(re.findall(r'\((\d+),([\d.]+)\)', g(r'^LINB N=256 (.*)$', d))); T['LINB'] = ' '.join('(%s,%s)' % t for t in L.items()); T['LB1'], T['LB2'], T['LB3'] = ['%.2f' % float(L[t]) for t in ('110', '140', '170')]; T['LB4'] = '%.2f' % float(g(r'^LINB N=256 .*t=184: (\S+)', d))
    T['COARSE'] = g(r'false caustic at t=(\d+)', d)
    assert float(g(r'up to t=184: (\S+)$', d)) < 1e-4 and float(g(r'^ILLPOSED.*exponent (\S+)', c)) == .251 and all(x == '1.049144' for x in re.findall(r'^FROM-WAVE.*r=(\S+)$', c, re.M)) and '%.2f' % (10*float(g(r'over f: (\S+) r', c))) == '0.84'
    for k, i in (('INC', 1), ('ISO', 2)): T[k] = '%s$ and $%s' % tuple(g(r'^LINEAR %s incompressible (\S+) isothermal cs=20 (\S+)' % n, c, i) for n in ('linA', 'linB'))
    assert '= 2.642 orbits' in c and '=16.5997 ' in c and 'sigma=0.419031110 ' in c; return T
def text():
    T = tokens(); tex = open(os.path.join(here, '..', 'dust-caustics.tex'), encoding='utf-8').read(); bad = n = 0
    if sys.argv[1:] == ['control']: T['LAM1'] = '%.2f' % (float(T['LAM1'])+.01)
    for l in open(os.path.join(here, 'fragments.txt'), encoding='utf-8').read().split('\n'):
        if l:
            n += len(re.findall('<<.*?>>', l)); f = re.sub('<<(.*?)>>', lambda m: T[m[1]], l)
            if f not in tex: bad += 1; print('DIFFERENT:', f[:120])
    print('numbers and curves compared', n, 'fragments that differ', bad); return bad == 0 and n > 50
def compare(new):
    bad = n = 0; num = re.compile(r'-?\d+\.?\d*(?:e[-+]?\d+)?')
    for f in ('program_one', 'program_two', 'numbers_main', 'numbers_linB'):
        if not os.path.exists(os.path.join(new, f+'.log')): continue
        A, B = [[l for l in open(os.path.join(p, f+'.log'), encoding='utf-8').read().split('\n') if l and not re.match(r'MB |  order|IDENTITIES|series done|SHEET|RANDOM', l)] for p in (LOGS, new)]; n += 1
        if len(A) != len(B): bad += 1; print('DIFFERENT number of lines', f); continue
        for x, y in zip(A, B):
            u, v = num.findall(x), num.findall(y)
            if num.sub('#', x) != num.sub('#', y) or any(abs(float(p)-float(q)) > 2e-3*(1+abs(float(p))) for p, q in zip(u, v)): bad += 1; print('DIFFERENT', f, y[:120])
            if x.startswith('RESULT') and x != y: bad += 1; print('DIFFERENT', y)
    print('logs compared', n, 'lines that differ', bad); return bad == 0 and n > 0
if __name__ == '__main__':
    good = compare(sys.argv[2]) if sys.argv[1:2] == ['compare'] else text(); print('RESULT', 'PASS' if good else 'FAIL'); sys.exit(not good)

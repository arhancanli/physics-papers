"""Compares logs with the paper.  Usage: check_paper.py LOGFOLDER [control]
Every log must end with its expected line, contain no failed test, and the numbers quoted in the paper must agree with the logs.
With "control" one number of the paper or one line of a log is changed in memory; each change must be noticed."""
import os
import re
import sys
here = os.path.dirname(os.path.abspath(__file__))
logs = sys.argv[1]
P, C = 'RESULT PASS', 'RESULT CONTROLS REFUTED'
expect = dict(inputs=P, inputs_control=C, comparison_1=P, comparison_2=P, fields_1=P, fields_2=P, counter_1=P, counter_1_control=C, counter_2=P,
              box_1=P, box_1_control=C, box_2=P, box_2_control=C, integral_1=P, integral_1_control=C, integral_2=P, lemmas=P, lemmas_control=C, controls=C)
tex0 = open(os.path.join(here, '..', 'bose-hubbard-fixed-twist.tex'), encoding='utf8').read()
log0 = {}
for n in expect:
    f = os.path.join(logs, n + '.log')
    log0[n] = open(f, encoding='utf8').read() if os.path.exists(f) else ''


def nums(text, pattern):
    return [float(x) for g in re.findall(pattern, text) for x in ([g] if isinstance(g, str) else g)]


def problems(tex, log):
    out = ['%s: last line' % n for n, w in expect.items() if not log[n].strip() or log[n].strip().split('\n')[-1] != w]
    out += ['%s: failed test' % n for n in expect if re.search(r'BAD|WRONG|FAIL|Traceback', log[n])]
    if out:
        return out
    has = lambda s: s in tex

    def need(name, value):
        if not value:
            out.append(name)
    tw = nums(log['box_1'], r'upper side ([\d.]+) ([\d.]+) ([\d.]+)') + nums(log['box_2'], r'energy/upper bound ([\d.]+)')
    need('twist energies in the small box', len(tw) == 30 and has('between $0.85$ and $1$ times the upper bound') and .85 <= min(tw) < .86 and max(tw) <= 1)
    a, b = nums(log['integral_1'], r'rho = 0\.5, .*?: ([\d.]+)')[0], nums(log['integral_2'], r'rho = 0\.5000, .*?: ([\d.]+)')[0]
    need('value of the certified inequality', has('it is $0.04$ and $0.02$ at $\\varrho=\\half$') and round(a, 2) == .04 and round(b, 2) == .02)
    e = nums(log['counter_1'], r'two copies (-[\d.]+) <') + nums(log['counter_2'], r'two copies (-[\d.]+) <')
    need('counterexamples', len(e) == 4 and has('below $-8.89$') and has('below $-13.87$') and sorted(x < -13.87 for x in e) == [False, False, True, True] and all(-8.90 < x < -8.89 for x in e if x > -10))
    need('graph with 26 sites', has('$K_{13,13}$') and 'm = 13:' in log['counter_2'])
    r = nums(log['inputs'], r'\(value (\d+)\)')[0]
    need('ratio of the two sides', has('$3.5\\cdot10^5$') and 350000 <= r < 360000)
    need('number for the energy', has('\\Xi\\ge0.2668>\\frac{17}{64}') and nums(log['inputs'], r'Xi >= ([\d.]+) on')[0] >= .2668)
    f = nums(log['fields_1'], r'right/left ([\d.]+)') + nums(log['fields_2'], r'ascent ([\d.]+)')
    need('two states in two fields', len(f) == 8 and has('at most $0.23$ times the left') and max(f) <= .23)
    need('theorem', has('\\frac{10^{-4}}8\\,\\frac U{U+26}\\,\\varrho^2\\,\\abs\\varphi^2L') and has('c=1.25\\cdot10^{-5}\\,U/(U+26)') and has('1.1025\\cdot10^{-4}')
         and [tex.count(x) for x in ('0.0105', '0.0105\\,(1-t)', '0.0105\\,\\varrho')] == [7, 2, 4])
    return out


if len(sys.argv) > 2 and sys.argv[2] == 'control':
    changes = [(lambda t: t.replace('$-13.87$', '$-13.88$'), None), (lambda t: t.replace('between $0.85$', 'between $0.90$'), None), (lambda t: t.replace('0.2668', '0.2670'), None),
               (lambda t: t.replace('at most $0.23$', 'at most $0.20$'), None), (None, ('lemmas', 'ok   ', 'BAD  ')), (None, ('counter_1', 'RESULT PASS', '')), (None, ('box_1', '0.852', '0.752'))]
    missed = 0
    for i, (ft, fl) in enumerate(changes):
        t, l = ft(tex0) if ft else tex0, dict(log0)
        if fl:
            l[fl[0]] = l[fl[0]].replace(fl[1], fl[2])
        missed += not problems(t, l) or (t == tex0 and l == log0)
    print('changes noticed: %d of %d' % (len(changes) - missed, len(changes)))
    print('RESULT CONTROLS REFUTED' if not missed else 'RESULT FAIL')
    sys.exit(missed > 0)
p = problems(tex0, log0)
for x in p:
    print('BAD', x)
print('logs: %d, numbers of the paper compared: 8 groups' % len(expect))
print('RESULT PASS' if not p else 'RESULT FAIL')
sys.exit(len(p) > 0)

# False statements that must be rejected. Every line must end with "rejected" (one counter-check with a true statement: "accepted"); the program ends with CONTROLS OK only if all of them are.
import sys, os, json, tempfile; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction; import subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, 'data'); bad = []
def say(t, rejected): print('%-108s %s' % (t, 'rejected' if rejected else 'ACCEPTED: CONTROL FAILED'), flush=True); bad.extend([] if rejected else [t])
P = {json.loads(l)['n']: json.loads(l) for l in open(D+'/h2_points.jsonl')}
# 1. a lower bound of E(163/64) that is too high by about 5e-4: the test of program B must fail with certainty (ratio above 1), not only be undecided
import h2_engine_B as B
up, q, v = B.check(D+'/coef/h2_163.json', P[163]['U'], P[163]['L']+4.7e-4); say('program B, R = 163/64, lower bound raised by 4.7e-4: ratio %s must be < 1' % q.str(6), bool(q > 1))
# 2. counts of levels at an energy that is too high
import h2_levels_A as LA, h2_levels_B as LB
say('program A, at most one level of the two ions below -.9 at R = 1.4', not LA.certify(1.4, -.9)[0]); say('program B, at most one level of the two ions below -.9 at R = 89/64', not LB.certify(89/64, -.9, 1)); say('program B, at most two levels below -.6 at R = 89/64', not LB.certify(89/64, -.6, 2))
# 3. the step from points to intervals with data that are too weak for the conclusion: all lower bounds lowered by 5e-4, or the points near the minimum removed
# (one single weaker bound is no control: the remaining points suffice, and the statement stays true)
def signs(prog, change):
    with tempfile.TemporaryDirectory() as t:
        f = os.path.join(t, 'p.jsonl')
        with open(f, 'w') as g:
            for n in sorted(P):
                d = change(dict(P[n]))
                if d: g.write(json.dumps(d)+'\n')
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, prog), f, D+'/h2_grid_second.jsonl'], capture_output=True, text=True).stdout.strip().split('\n')[-1]; return 'FAIL' in r or 'OK' not in r
def low(d):
    d['L'] -= 5e-4
    return d
gap = lambda d: None if 90 < d['n'] < 100 else d
for prog in ('h2_signs_A.py', 'h2_signs_B.py'): say(prog+': all lower bounds lowered by 5e-4', signs(prog, low)); say(prog+': the points between 90/64 and 100/64 removed', signs(prog, gap))
# 4. large distances: the constants are not good enough for R >= 12
r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'large_A.py'), os.path.join(tempfile.gettempdir(), 'large_control.json'), '1/10', '12'], capture_output=True, text=True); say("program A, E' > 0 for all R >= 12 with the constants of Section 7", 'RESULT large A' in r.stdout and r.stdout.strip().endswith('FAIL'))
r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'large_B.py'), D+'/large_ab.json', '13'], capture_output=True, text=True); say("program B, E' > 0 for all R >= 13 with the constants of Section 7", 'RESULT large B' in r.stdout and r.stdout.strip().endswith('FAIL'))
r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'gap_B.py'), 'bad'], capture_output=True, text=True); say('program B, gap lemma with five constants that are too strong', '5 of 5 rejected : OK' in r.stdout)
# 5. middle region: one matrix entry of the family [4.8, 5.8] changed by 1e-4 of its size; levels of the two ions too high by .01
import shutil; from decimal import Decimal
IDS = ['10', '09', '08', '07', '06', '05', '04']; env = dict(os.environ, TOP='14.05')
with tempfile.TemporaryDirectory() as t:
    shutil.copytree(D+'/mat', t+'/mat'); f = t+'/mat/fam04_0.jsonl'; L = [json.loads(l) for l in open(f)]
    for d in L:
        if (d['A'], d['i'], d['B'], d['j'], d['w']) == ('K', 0, 'K', 0, 'r'): d['mid'] = str(Decimal(d['mid'])*(1+Decimal('1e-4')))
    open(f, 'w').write('\n'.join(map(json.dumps, L))+'\n'); r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'mid_A.py'), D+'/fam', t+'/mat']+IDS, capture_output=True, text=True, env=env); say('program A, middle region with one matrix entry of [4.8,5.8] changed by 1e-4 of its size', r.stdout.strip().endswith(': FAIL') and 'family 05' in r.stdout)
import mid_A; say('program A, at most two levels of the two ions below a value .01 above the third pair level at R = 8', not mid_A.third(8.0, -.8011-1/8+.01)[0]); true = mid_A.third(8.0, -.8011-1/8-.003)[0]; print('%-108s %s' % ('counter-check with a TRUE statement: the same count at a value .003 below the third pair level', 'accepted' if true else 'NOT ACCEPTED: CONTROL FAILED')); bad.extend([] if true else ['true statement'])
# 6. program B of the middle region: one value of eps' off by one part in a thousand (the surplus points must disagree); residuals ten times larger at all points of [4.8, 5.8] (the inequality must fail)
def nodes(change, ids):
    with tempfile.TemporaryDirectory() as t:
        shutil.copytree(D+'/nodR', t+'/n'); change(t+'/n'); r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'mid_R.py'), 'run', D+'/fam', t+'/n', D+'/lev', D+'/qs.json']+ids, capture_output=True, text=True, env=env); return r.stdout+r.stderr
def edit(f, g):
    L = [json.loads(l) for l in open(f)]; g(L); open(f, 'w').write('\n'.join(map(json.dumps, L))+'\n')
def one(L): L[5]['zz'][0] = str(Decimal(L[5]['zz'][0])*Decimal('1.001'))
def ten(L):
    for d in L:
        for k in ('rr', 'zz'): d[k] = [str(Decimal(d[k][0])*10), d[k][1]*10]
say("program B, middle region with one value of eps' changed by one part in a thousand", 'check point' in nodes(lambda t: edit(t+'/rB10_00.jsonl', one), ['10'])); say('program B, middle region with residuals ten times larger on [4.8,5.8]', nodes(lambda t: edit(t+'/rB04_00.jsonl', ten), IDS).strip().endswith(': FAIL'))
print('CONTROLS OK' if not bad else 'CONTROLS FAILED %d' % len(bad))

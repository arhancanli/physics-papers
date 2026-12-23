# Test of the controls of program 2: a control may count as refused only if the program ran on its input and refused it for the
# reason that the control aims at.  usage: python checks/controls_check.py
# (a) without the files with the starting values every control must end with an error and without a RESULT line;
# (b) with centre() and shoot() replaced by functions that report success, or that crash, or that fail too early,
#     no control may be reported as refused for the expected reason.
import sys, os, io, shutil, subprocess, tempfile, contextlib, importlib.util
SRC = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'program2', 'collapse_ball.py')
KINDS = [(n, k) for n in (0, 4) for k in ('heat_sign', 'neighbour', 'shift=1e-10', 'small_block')]
bad = 0
def report(name, ok):
    global bad
    bad += not ok
    print(('ok   ' if ok else 'FAIL ') + name)

with tempfile.TemporaryDirectory() as d:
    shutil.copy(SRC, d)
    for n, k in KINDS:
        q = subprocess.run([sys.executable, '-I', os.path.join(d, 'collapse_ball.py'), 'control', str(n), k],
                           capture_output=True, text=True)
        report('no starting values, n=%d %s: error, no RESULT line' % (n, k),
               q.returncode not in (0, 4, 5) and 'RESULT' not in q.stdout and 'FileNotFoundError' in q.stderr)

def load():
    s = importlib.util.spec_from_file_location('cb', SRC)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    m.manifold = lambda fr, be, d: ({}, {})
    return m
def centre_stub(m, low):
    def f(al, c, be, x0, K, upper=None):
        v = [m.arb(q) for q in low(float(c.c[0]))]
        if upper is not None: upper.extend(v)
        return None, None, v
    return f
def run(m, *argv):
    """(exit status or name of the exception, printed text)"""
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        try: st = m.main(list(argv))
        except Exception as ex: st = type(ex).__name__
    return st, out.getvalue()
def refuse(ex):
    def f(*a, **k): raise ex
    return f

m = load()
m.centre, m.shoot = centre_stub(m, lambda c: [1] * 4), lambda *a, **k: (None, None, {})
st, t = run(m, 'control', '0', 'heat_sign')
report('heat_sign, everything reported as good: accepted (ok=True), not a refusal', st == 5 and 'ok=True expected_refusal=False' in t)
m.shoot = refuse(m.Refused('stub'))
st, t = run(m, 'control', '0', 'heat_sign')
report('heat_sign, orbit lost but all signs positive: not the expected reason', st == 5 and 'expected_refusal=False' in t)
m.centre = centre_stub(m, lambda c: [-1] * 4)
st, t = run(m, 'control', '0', 'heat_sign')
report('heat_sign, signs negative also for c>0: not the expected reason', st == 5 and 'expected_refusal=False' in t)
m.centre = centre_stub(m, lambda c: [1 if c > 0 else -1] * 4)
st, t = run(m, 'control', '0', 'heat_sign')
report('heat_sign, signs follow c and the orbit is lost: the expected refusal', st == 0 and 'ok=False expected_refusal=True' in t)
for kind in ('heat_sign', 'neighbour', 'shift=1e-10', 'small_block'):
    m.shoot = refuse(ZeroDivisionError('stub'))
    st, t = run(m, 'control', '0', kind)
    report(kind + ', crash in shoot: error, no RESULT line', st == 'ZeroDivisionError' and 'RESULT' not in t)
    if kind == 'heat_sign': continue
    m.shoot = refuse(m.Refused('stub'))
    st, t = run(m, 'control', '0', kind)
    report(kind + ', orbit lost before the square is centred: not the expected reason', st == 5 and 'expected_refusal=False' in t)
print('RESULT controls_check ok=%s' % (bad == 0))
sys.exit(bad != 0)

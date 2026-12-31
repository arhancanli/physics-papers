"""Shared helpers: memory limit, tests, controls. A test prints 'TEST ... ok' or 'TEST ... FAIL'; a control is a damaged
statement that must be refused: 'CONTROL ... : refused' or 'CONTROL ... : ACCEPTED'."""
import resource, sys
FAILED = []
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 280: print('FAIL memory', m); sys.exit(76)
    return m
def test(name, ok, info=''):
    peak(); print('TEST', name, info, 'ok' if ok else 'FAIL', flush=True)
    if not ok: FAILED.append(name)
def control(name, accepted, info=''):
    peak(); print('CONTROL', name, info + ':', 'ACCEPTED' if accepted else 'refused', flush=True)
    if accepted: FAILED.append(name)
def end():
    print('peak MB %.0f' % peak()); print('RESULT ok' if not FAILED else 'RESULT FAIL ' + ', '.join(FAILED))

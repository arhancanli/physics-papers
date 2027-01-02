import sys, resource
OK = [True]
def check(name, good, info=''):
    print(('PASS ' if good else 'FAIL ') + name + (': ' + str(info) if info != '' else '')); OK[0] &= bool(good); sys.stdout.flush()
def must_fail(name, violated, info=''):
    print(('PASS control, must fail: ' if violated else 'FAIL control was accepted: ') + name + (': ' + str(info) if info != '' else '')); OK[0] &= bool(violated); sys.stdout.flush()
def end():
    print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)))
    print('RESULT: all passed' if OK[0] else 'RESULT: FAILED'); sys.exit(0 if OK[0] else 1)
def memory(limit=280):
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3) > limit: print('FAIL memory'); sys.exit(1)

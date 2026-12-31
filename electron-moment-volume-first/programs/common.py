import resource, sys
def peak():
    p = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
    if p > 280: print('STOP: memory', p); sys.exit(3)
    return p
class Tests:
    def __init__(self): self.ok = True
    def test(self, name, good, *a): self.ok &= bool(good); print('TEST', name+':', 'ok' if good else 'FAIL', *a, flush=True)
    def control(self, name, refused, *a): self.ok &= bool(refused); print('CONTROL', name, *a, end=''); print(': refused' if refused else ': ACCEPTED', flush=True)
    def end(self): print('peak MB', round(peak())); print('RESULT ok' if self.ok else 'RESULT FAIL'); sys.exit(0 if self.ok else 1)

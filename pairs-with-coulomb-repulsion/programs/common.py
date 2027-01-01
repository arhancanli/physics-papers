ok = True
def check(name, good, control=False):        # a control is a false version: it passes if the false statement is refused
    global ok; ok = ok and bool(good); print(("PASS" if good else "FAIL")+(" control, must fail: " if control else ": ")+name)
def finish():
    import resource, sys
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == "darwin" else 1e3); print("peak memory %.0f MB" % m); print("RESULT: all passed" if ok else "RESULT: FAILED"); sys.exit(0 if ok else 1)

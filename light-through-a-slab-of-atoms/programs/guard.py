# Optional protection of a shared computer. Nothing happens unless the variables are set:
# SLAB_HOLD_FILE (do not start while this file exists), SLAB_MAX_LOAD (do not start above this load), SLAB_MAX_MB (stop above this memory).
import os, resource, sys
def guard():
    f = os.environ.get('SLAB_HOLD_FILE'); l = os.environ.get('SLAB_MAX_LOAD')
    if f and os.path.exists(f): sys.exit('REFUSED: hold file present')
    if l and os.getloadavg()[0] >= float(l): sys.exit('REFUSED: load')
def mem():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    m = os.environ.get('SLAB_MAX_MB')
    if m and r > float(m): sys.exit('STOPPED: memory %.0f MB' % r)
    return r

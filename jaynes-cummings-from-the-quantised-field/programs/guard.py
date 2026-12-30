# Refuses to start on a busy computer (load of 48 or more, on larger machines not below the number of processors, or on macOS less than 40 per cent free memory), or if the file named in the
# environment variable STOPFILE exists; stops above a memory limit.
import os, re, resource, subprocess, sys
def guard(limit_mb=100):
    if os.path.exists(os.environ.get('STOPFILE') or '/nonexistent/stop'): sys.exit('REFUSED: stop file')
    if os.getloadavg()[0] >= max(48, os.cpu_count() or 1): sys.exit('REFUSED: load')
    if sys.platform == 'darwin':
        m = re.search(r'free percentage:\s*(\d+)', subprocess.run(['/usr/bin/memory_pressure'], capture_output=True, text=True).stdout)
        if not m or int(m.group(1)) < 40: sys.exit('REFUSED: memory')
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'): os.environ[v] = '2'
def rss(limit_mb=1e9):
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
    if r > limit_mb: sys.exit('STOP: %.0f MB' % r)
    return r
check = rss

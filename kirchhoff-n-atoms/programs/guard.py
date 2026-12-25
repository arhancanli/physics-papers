"""Refuses to start on a busy machine: one-minute load >= 48, or (macOS) less than 40 per cent free memory, or the file named in the environment variable STOPFILE exists.
Limits the numerical libraries to one thread.  guard.mem() stops the program above 600 MB."""
import os, re, subprocess, sys, resource
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(v, '1')
def start():
    s = os.environ.get('STOPFILE')
    if s and os.path.exists(s): sys.exit('REFUSED: stop file')
    if os.getloadavg()[0] >= 48: sys.exit('REFUSED: load')
    if sys.platform == 'darwin':
        m = re.search(r'free percentage: (\d+)', subprocess.run(['memory_pressure'], capture_output=True, text=True).stdout)
        if not m or int(m.group(1)) < 40: sys.exit('REFUSED: memory')
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
def mem():
    if peak() > 600: sys.exit('STOPPED: above 600 MB')
start()

# Refuses to start on a busy computer (load of 48 or more, or on macOS less than 40 per cent free memory), or if the file named in the
# environment variable STOPFILE exists.  A watcher thread ends the program when it passes the memory limit (default 100 MB).
import os, re, resource, subprocess, sys, threading, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'): os.environ[_v] = '1'
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
def check(expected_mb=90, limit_mb=float(os.environ.get('MEMLIMIT', 100))):
    if os.path.exists(os.environ.get('STOPFILE') or '/nonexistent/stop'): print('REFUSED: stop file'); sys.exit(75)
    if os.getloadavg()[0] >= 48: print('REFUSED: load'); sys.exit(75)
    if sys.platform == 'darwin':
        m = re.search(r'free percentage:\s*(\d+)', subprocess.run(['/usr/bin/memory_pressure'], capture_output=True, text=True).stdout)
        if not m or int(m.group(1)) < 40: print('REFUSED: memory'); sys.exit(75)
    def watch():
        while True:
            if rss() > limit_mb-3: print('STOPPED: %.0f MB' % rss(), flush=True); os._exit(76)
            time.sleep(.02)
    threading.Thread(target=watch, daemon=True).start()
def mem(limit_mb=100): return rss()

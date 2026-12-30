# exit code 1 on a busy computer (load of 48 or more and not below the number of processors, or on macOS less than 40 per cent free memory), or if the file named in the environment variable STOPFILE exists
import os, re, subprocess, sys
if os.path.exists(os.environ.get('STOPFILE') or '/nonexistent/stop'): sys.exit('waiting: stop file')
if os.getloadavg()[0] >= max(48, os.cpu_count() or 1): sys.exit('waiting: load')
if sys.platform == 'darwin':
    m = re.search(r'free percentage:\s*(\d+)', subprocess.run(['/usr/bin/memory_pressure'], capture_output=True, text=True).stdout)
    if not m or int(m.group(1)) < 40: sys.exit('waiting: memory')

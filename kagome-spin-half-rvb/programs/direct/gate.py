"""Optional protection of a shared computer (macOS): with GUARD=1 a program refuses to start at load >= 48 or below 40 per cent free memory. Without GUARD it does nothing."""
import os,sys,subprocess
if sys.platform=='darwin' and os.environ.get('GUARD')=='1':
    free=int(subprocess.run(['memory_pressure'],capture_output=True,text=True).stdout.strip().split()[-1].rstrip('%'))
    if os.getloadavg()[0]>=48 or free<40: print('REFUSED: load %.0f, free memory %d per cent'%(os.getloadavg()[0],free),flush=True); sys.exit(75)

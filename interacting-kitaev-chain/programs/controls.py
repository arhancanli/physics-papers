# Controls for Certificate 1: both programs must refuse, and for the right reason.  usage: controls.py PATH_TO_CLUSTER_A
import os, subprocess, sys
here=os.path.dirname(os.path.abspath(__file__)); ok=True
A=lambda *a: subprocess.run([sys.argv[1],*a],capture_output=True,text=True).stdout.splitlines()[0]
B=lambda *a: subprocess.run([sys.executable,'-I','-B',os.path.join(here,'cluster_b.py'),*a],capture_output=True,text=True).stdout.splitlines()[0]
for name,args,why in (('beyond the phase boundary for attraction',('17','0.7,0.25,0'),'REFUSED, phi is not below 1'),('gap too large',('17','0.485,0.25,0.5'),'REFUSED, no positive solution in the odd sector'),('cluster too small',('9','0.485,0.25,0'),'REFUSED, phi is not below 1')):
    for p,f in (('A',A),('B',B)): l=f(*args); good=why in l; ok&=good; print('%s control, %s, program %s: %s'%('ok    ' if good else 'WRONG ',name,p,l.split('  (')[0]),flush=True)
print('RESULT controls '+('OK' if ok else 'FAIL')); sys.exit(not ok)

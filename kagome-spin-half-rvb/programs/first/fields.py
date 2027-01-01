"""What a candidate file says about itself must be what is claimed: window (named by the caller in the variable WINDOW, for example WINDOW=T1), patch (rows 54), r = 67/64, three open steps, w at its place (k0 = 0), one cut step (m = 1).
Without this test a file of another window or of another r under the same name would be proved for what it is, and the name in the log would be wrong."""
import os,sys
from fractions import Fraction
def check(D):
    want=os.environ.get('WINDOW',''); val=lambda k,d: D[k].item() if k in D.files else d
    win=str(D['window']); win='T'+win[1:] if win[:1]=='L' else win; r=Fraction(float(D['rc'])); rows=str(D['rows']); g=int(D['g']); k0=int(val('k0',0)); m=int(val('m',1)); bad=[]
    if not want: bad.append('no window named (WINDOW=...)')
    elif win!=want: bad.append('the file is for the window %s, claimed is %s'%(win,want))
    if r!=Fraction(67,64): bad.append('r = %s in place of 67/64'%r)
    if rows!='54': bad.append('rows %s in place of 54'%rows)
    if (g,k0,m)!=(3,0,1): bad.append('open steps, k0, m = %s in place of (3, 0, 1)'%((g,k0,m),))
    if bad: print('RESULT NOT proved, REFUSED:','; '.join(bad),flush=True); sys.exit(3)
    return 'window %s rows %s r 67/64'%(win,rows)

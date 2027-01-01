"""expand.py REDUCED.npz FULL.npz : candidate file of bigasym.py (Z in the basis of highest weights) -> file for two.py, verify1.py (blocks of S_z). The basis of highest weights is built by the same recursion (rvb.hwbasis), so nothing depends on the machine."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from rvb import *; from mkcert import szbasis
D=np.load(sys.argv[1]); out={k:D[k] for k in D.files if not (k[0]=='r' and '_' in k)}; only=os.environ.get('ONLY','')      # ONLY=Up : only this half and sign (memory)
for half in 'UL':
    js=[int(k.split('_')[1]) for k in D.files if k.startswith('r%sp_'%half)]
    if not js: continue
    n=int(round(np.log(sum((j+1)*len(D['r%sp_%d'%(half,j)]) for j in js))/np.log(3))); sec,B=szbasis(n)
    for name in 'pm':
        if only and only!=half+name: continue
        for m in sec: z=sum((B[j][m]@D['r%s%s_%d'%(half,name,j)].astype(float))@B[j][m].T for j in B if m in B[j]); out['Z%s%s_%d'%(half,name,m)]=(z+z.T)/2
np.savez(sys.argv[2],**out); print('RESULT expand',sys.argv[1].split('/')[-1],'halves and signs',only or 'all',sum(1 for k in out if k[0]=='Z'),'blocks')

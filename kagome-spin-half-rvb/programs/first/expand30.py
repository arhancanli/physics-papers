"""expand30.py REDUCED.npz [REDUCED2.npz] FULL.npz : files of s20c.py (upper half, highest weights) -> file for two30.py (blocks of S_z). ONLY=Up: only this half and sign. The lower half is the mirror image: legs in reverse order, factor (-1)^(number of labels 2)."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from rvb import *; from mkcert import szbasis
out={}; only=os.environ.get('ONLY','')
fs=[np.load(f) for f in sys.argv[1:-1]]
for D in fs:
    for k in D.files:
        if not (k[0]=='r' and '_' in k): out[k]=D[k]
for D in fs:
    for nm in 'pm':
        js=[int(k.split('_')[1]) for k in D.files if k.startswith('rU%s_'%nm)]
        if not js or (only and only[1]!=nm): continue
        n=int(round(np.log(sum((j+1)*len(D['rU%s_%d'%(nm,j)]) for j in js))/np.log(3))); sec,B=szbasis(n); lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n)).T; rev=lab[:,::-1]@(3**np.arange(n)[::-1]); sg=(-1.)**(lab==2).sum(1); pos=np.zeros(3**n,int)
        for m in sec: pos[sec[m]]=np.arange(len(sec[m]))
        for m in sec:
            z=sum((B[j][m]@D['rU%s_%d'%(nm,j)].astype(float))@B[j][m].T for j in B if m in B[j]); z=(z+z.T)/2
            if not only or only[0]=='U': out['ZU%s_%d'%(nm,m)]=z
            if not only or only[0]=='L': i=pos[rev[sec[m]]]; s=sg[sec[m]]; out['ZL%s_%d'%(nm,m)]=(z*s[:,None]*s[None,:])[np.ix_(i,i)]
np.savez(sys.argv[-1],**out); print('RESULT expand30',only or 'all',sum(1 for k in out if k[0]=='Z'),'blocks')

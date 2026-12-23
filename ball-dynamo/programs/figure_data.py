"""Data of the two figures, floating point, not certified. Writes ../figures/flow.tex and ../figures/growth.tex. Needs matplotlib (only for its contour finder)."""
import os,sys; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import numpy as np
from contourpy import contour_generator
r=np.linspace(0,1,401); th=np.linspace(0,np.pi,401); R,T=np.meshgrid(r,th); X,Z=R*np.sin(T),R*np.cos(T); s=np.sin(np.pi*R)
psi=R**2*s*np.sin(T)**2*np.cos(T); uph=3*R*s*np.sin(T)*np.cos(T)           # stream function of the meridional part (up to a factor), azimuthal velocity
def thin(L,sg,every):
    L=L[::every] if len(L)<=2 or np.hypot(*(L[0]-L[-1]))<1e-9 else np.vstack([L[::every],L[-1:]]); return ' '.join('(%.4f,%.4f)'%(sg*x,z) for x,z in L)
out=[]
g=contour_generator(X,Z,psi)
for f in (.15,.35,.55,.75,.92):
    for sg in (1,-1):
        for L in g.lines(sg*f*psi.max()):
            c=L[len(L)//2]; closed=np.hypot(*(L[0]-L[-1]))<1e-6; out.append(r'\draw[stream] plot coordinates {%s}%s;'%(thin(L,-1,9),' -- cycle' if closed else ''))
g=contour_generator(X,Z,uph)
for f in (.1,.3,.5,.7,.9):
    for sg,st in ((1,'east'),(-1,'west')):
        for L in g.lines(sg*f*uph.max()): out.append(r'\draw[%s] plot coordinates {%s} -- cycle;'%(st,thin(L,1,9)))
open(H+'/../figures/flow.tex','w').write('\n'.join(out)+'\n'); print('flow',len(out),'curves; max u_phi %.3f'%uph.max())
from program1 import Mode,Zeros
K=60; Zr=Zeros(K); res={}
for m in (0,1,2):
    M=Mode(m,K,Zr); Rm=np.unique(np.concatenate([np.linspace(0,66,45),[53.5625]])); res[m]=[(x,np.linalg.eigvals(x*M.W-np.diag(M.k2)).real.max()) for x in Rm]; print('m',m,[(x,round(y,4)) for x,y in res[m] if x in (0.,15.,30.,45.,54.,66.,53.5625)],flush=True)
open(H+'/../figures/growth.tex','w').write('\n'.join(r'\addplot[%s] coordinates {%s};'%({1:'very thick,blue!60!black',0:'thick,dashed,red!70!black'}[m],' '.join('(%.3f,%.4f)'%q for q in res[m])) for m in (1,0))+'\n')
for m in res: print('table 3, m=%d:'%m,' '.join('%.2f'%dict(res[m])[x] for x in (0.,15.,30.,45.,54.,66.)))
print('RESULT figure data OK')

# Direct search, in the limit formula, for the largest sigma and the smallest F of contacts that may mix the valleys
from common import *
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def Z(p,cls):
    X=np.array([[p[0]+1j*p[1],p[2]+1j*p[3]],[p[4]+1j*p[5],p[6]+1j*p[7]]]); A=np.array([[p[8],p[9]+1j*p[10]],[p[9]-1j*p[10],p[11]]]); Y=X@X.conj().T
    if cls=='time reversal': Y=(Y+TAU@Y.T@TAU)/2; A[1,1]=A[0,0]
    return (Y+(0 if cls=='no potential' else 1j*A))[None]
def val(p,cls,w): s,F=two(Z(p[:12],cls),Z(p[12:],cls)); return s[0]/LIM if w=='s' else -F[0]
top={}
for w,name in (('s','largest sigma/(4/pi)'),('F','smallest F')):
    for cls in ('time reversal','no potential','magnetic with potential'):
        v=[]
        for i in range(8 if w=='s' else 5): r=minimize(lambda p:-val(p,cls,w)+1e3*max(0,abs(p).max()-60),rng.normal(size=24)*np.exp(rng.normal()),method='Powell',options=dict(maxiter=12,maxfev=6000)); v.append(-r.fun)
        top[w,cls]=max(v); print(name,'|',cls,'|','%.6f'%abs(max(v)),'median of the starts %.4f'%abs(np.median(v)),flush=True)
        if w=='s': test('  below the ceiling',max(v)<KAPPA+1e-6)
control('a ceiling lower by one part in a thousand',top['s','time reversal']<KAPPA*.999)
finish()

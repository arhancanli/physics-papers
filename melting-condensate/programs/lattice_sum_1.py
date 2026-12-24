# Certificate 1 for Lemma 5.3: J(N_t;g)<1, g=gamma^2. Upper sums over cells; the maximum of |D|/(G-|D|) on a cell follows from its corners (cos is monotone on [0,pi]).
# For cos p_0=+-1 the singular part is Watson's integral W<=1.5164: average of D/(G-D) = G W/3-1; the correction where D<0 is bounded.
# Only positive terms are added, relative rounding error below 1e-9; this margin is added. The control uses lower sums: J(4;2.7)>1, there the method fails.
import numpy as np, sys
W=1.5164; n=300; c=np.cos(np.pi*np.arange(n+1)/n); hi,lo=c[:-1],c[1:]
def cells(f): return sum(f(hi[i]+hi[:,None]+hi[None,:],lo[i]+lo[:,None]+lo[None,:]).mean() for i in range(n))/n
def upper(a,G): return cells(lambda H,L:(lambda s:s/(G-s))(np.maximum(abs(a+H),abs(a+L))))
def corr(a,G): return cells(lambda H,L:(lambda s:s/(G-s)+s/(G+s))(np.maximum(-(a+L),0)))
def lower(a,G): return cells(lambda H,L:(lambda s:s/(G-s))(np.where((a+H)*(a+L)<=0,0,np.minimum(abs(a+H),abs(a+L)))))
def modes(N,g): return [g*abs(np.cos(2*np.pi*k/N)) for k in range(1,N//2)]       # each occurs twice, besides k=0 and N/2
def J(N,g): G=g+3; return (2*(G*W/3-1+corr(g,G))+2*sum(upper(a,G) for a in modes(N,g)))/N+1e-9
def Jlow(N,g): G=g+3; return (2*lower(g,G)+2*sum(lower(a,G) for a in modes(N,g)))/N-1e-9
bad=0
for N,g,b in ((4,1,.787),(4,2.25,.986),(6,1,.734),(6,2.75,.967),(8,1,.716),(8,3,.963),(12,1,.703),(12,3.25,.968)):
    j=J(N,g); bad+=j>b; print('N_t',N,'gamma^2',g,'J <= %.5f'%(j+5e-6),'needed',b,'ok' if j<=b else 'FAIL',flush=True)
j=Jlow(4,2.7); bad+=j<=1; print('control: N_t 4 gamma^2 2.7 J >= %.4f'%(j-5e-5),'(above 1, as it must be)' if j>1 else 'WRONG')
print('RESULT program 1 lattice sums','PASS' if not bad else 'FAIL'); sys.exit(int(bad>0))

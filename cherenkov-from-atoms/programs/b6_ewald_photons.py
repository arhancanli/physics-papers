import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import ewald; ewald.guard(); ewald.limit(); from ewald import *
import bound
al=1/137.036
for r0 in (.5,.4,.2):
    N=hi=lo=0; M=200; w1,w2=2*pi*.3/700,2*pi*.3/400
    for i in range(M):
        w=w1+(i+.5)*(w2-w1)/M; t,h,l,eta,k=bound.E(w,1.5,r0,.9,2.05/r0); c=al*(w2-w1)/M/.3*1e7; N+=t*c; hi+=h*c; lo+=l*c
    w=2*pi*.3/400; e=bound.E(w,1.5,r0,.9,2.05/r0); act=[float(D(1.5,w,.9,b,r0,8,64))-(1-1/1.35**2) for b in ((.5,.5),(.3,.1),(.05,.02))]
    print(f'r0={r0}: photons/cm {N:.2f} +{hi:.3f} -{lo:.3f}; at 400 nm bound {e[1]:.1e}/{e[2]:.1e}; actual D-FT',*(f'{x:+.1e}' for x in act))
print('MB',rss())

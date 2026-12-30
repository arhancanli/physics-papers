# Program 1, three-body part: the 72 intervals of q that cover [0,32] and the options of each; prints one command line per interval
import sys
def grid():
    Q=[(0.,.003)]; q=.003
    while q<32:
        r=1.2 if q<.1 else 1.18 if q<.3 else 1.1 if q<.7 else 1.07 if q<2 else 1.1 if q<4 else 1.15 if q<16 else 1.25; n=min(32.,float('%.5g'%(q*r))); n=32. if n>30.5 else n; Q.append((q,n)); q=n
    return Q
def opt(q): return 'rmax=22 r0=1e-4' if q<.003 else 'rmax=22' if q<.3 else 'rmax=24' if q<16 else 'rmax=27'
if __name__=="__main__":
    for i,(a,b) in enumerate(grid()): print('Q%03d p1_interval.py %s %s %s'%(i,a,b,opt(a)))

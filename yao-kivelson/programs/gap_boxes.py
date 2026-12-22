"""Fermion gap of the vortex-free star lattice, second program: adaptive bisection of boxes in (x,k1,k2), no code shared with the grid program.
On a box with centre c and half widths (rx,r1,r2) Weyl's inequality gives |E| >= |E|(c) - 2 rx - 2 x_max max(r1,r2).
Usage: python3 gap_boxes.py ; prints whether |E| >= 0.20 on [1/2,8/5], |E| >= 0.85 at x=1; control: |E| >= 0.95 at x=1 must fail."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
def ham(p):                                                       # sites: up 0,1,2 and down 3,4,5 (colour of the edge minus 1); rings run through the colours 1,3,2
    x,k1,k2=p.T; H=np.zeros((len(p),6,6),complex)
    for o in (0,3):
        for a,b in ((0,2),(2,1),(1,0)): H[:,o+a,o+b]+=2j; H[:,o+b,o+a]-=2j
    for a,ph in enumerate((np.exp(-1j*k2),np.exp(-1j*k1),np.ones(len(p)))): H[:,a,a+3]+=2j*x*ph; H[:,a+3,a]+=np.conj(2j*x*ph)
    return H
def certify(x0,x1,target,limit=4000000):
    boxes=np.array([[(x0+x1)/2,0,0,(x1-x0)/2,np.pi,np.pi]]); count=0
    while len(boxes):
        count+=len(boxes)
        if count>limit: return False,count
        nxt=[]
        for a in range(0,len(boxes),20000):
            b=boxes[a:a+20000]; g=np.abs(np.linalg.eigvalsh(ham(b[:,:3]))).min(1); lip=2*b[:,3]+2*(b[:,0]+b[:,3])*np.maximum(b[:,4],b[:,5])
            if (g<target).any(): return False,count              # the value at a centre is already below the target
            b=b[g-lip-1e-9<target]
            if len(b):
                w=np.stack([2*b[:,3],2*(b[:,0]+b[:,3])*b[:,4]*1.0001,2*(b[:,0]+b[:,3])*b[:,5]],1).argmax(1); r=np.arange(len(b))
                lo,hi=b.copy(),b.copy(); h=b[r,3+w]/2; lo[r,3+w]=h; hi[r,3+w]=h; lo[r,w]-=h; hi[r,w]+=h; nxt+=[lo,hi]
        boxes=np.concatenate(nxt) if nxt else np.zeros((0,6))
    return True,count
if __name__=="__main__":
    for a,b,t in ((.5,1.6,.20),(1.,1.,.85),(1.,1.,.95)): ok,c=certify(a,b,t); print("RESULT |E| >= %.2f for all k and %.2f <= x <= %.2f: %s (%d boxes)"%(t,a,b,"certified" if ok else "NOT certified",c),flush=True)

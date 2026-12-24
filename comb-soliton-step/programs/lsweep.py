# Program 2, sweep: lsweep.py NAME START END HMAX HMIN  (dyadic); certificates with constant K on patches, glued by uniqueness balls in the norm |.|_1
import sys, os, json, time, resource, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import lyap as Y
from flint import arb
OUT=os.environ.get('OUT') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','logs')
def ev(o,t): 
    p=lambda c: [sum((arb(float(c[q][k]))*arb(t)**q for q in range(len(c))),arb(0)) for k in range(Y.NU+1)]
    return p(o['a']),p(o['b'])
def dist(o1,t1,o2,t2):                       # |.|_1 distance, norm of patch 2
    a,b=ev(o1,t1); x,y=ev(o2,t2); Z=arb(o2['z0']); return Y.UP(sum(((1 if k==0 else 2)*(Y.DA*k*k+Z)*((a[k]-x[k])**2+(b[k]-y[k])**2) for k in range(Y.NU+1)),arb(0)).sqrt())
def cs(A,B,z):                               # trial rates from floating eigenvalues of the even sector
    e=np.linalg.eigvals(-np.eye(2*Y.N+2)+Y.JM(Y.Hf(A,B,z,0))); g=-max(e.real); return (min(.2,.5*g),.3) if g>0 else None
def main():
    name,a,b,hm,hn=sys.argv[1],*[float(x) for x in sys.argv[2:6]]; cur=a; h=hm; prev=None; t0=time.time(); log=open(os.path.join(OUT,'lyap_%s.jsonl'%name),'w'); zb=float(os.environ.get('ZBASE','6')); A,B=Y.pulse(zb); n=0; worst=9; mr=0
    m=max(1,int(abs(a-zb)/.1+1))
    for i in range(1,m+1): z=zb+(a-zb)*i/m; A,B=Y.newton(A,B,z)
    while cur<b:
        h=min(h,b-cur); o=None
        while h>=hn:
            z=cur+h; A1,B1=Y.newton(A,B,z); c=cs(A1,B1,z); o=Y.certificate(z,h,A1,B1,c) if c else None
            if o is not None and prev is not None:
                g=dist(prev,prev['h'],o,-h)*1.0001+prev['r']*(max(1.,o['z0']/prev['z0']))**.5*1.0001; o['glue']=g
                if g>o['R']: o=None
            if o is not None: break
            h/=2
        if o is None: print('STOP at',cur,'c',c,flush=True); break
        log.write(json.dumps({k:v for k,v in o.items() if k not in 'ab'})+'\n'); log.flush(); prev=o; cur=z+h; A,B=A1,B1; n+=1; mr=max(mr,o['r']); worst=min(worst,o['c'][0])
        if n%10==0: print(n,'z=%.6f h=%.1e r=%.1e kap=%.0f c=%.3f %.0fs'%(cur,o['h'],o['r'],o['kap'],o['c'][0],time.time()-t0),flush=True)
        h=min(hm,2*h)
    print('RESULT lyap',name,'N',Y.N,'f',str(Y.fq),'patches',n,'covered [%.9f,%.9f]'%(a,cur),'min c_even %.4f'%worst,'c_odd 0.3','max r %.1e'%mr,'%.0fs MB %.0f'%(time.time()-t0,resource.getrusage(0).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)),'OK' if cur>=b else 'INCOMPLETE',flush=True)
main()

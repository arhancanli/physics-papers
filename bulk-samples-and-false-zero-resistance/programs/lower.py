# Continue lowering the contrast from a stored design, then test random changes of every block. usage: lower.py CASE,MESH ...
import sys,time; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))); from design import *
for a in sys.argv[1:]:
    case,mf=a.split(','); mf=int(mf); fn=__import__('os').path.dirname(__import__('os').path.abspath(__file__))+"/patterns/design_%s_%d_1_0.txt"%(case,mf)
    try: x=np.loadtxt(fn)
    except OSError: print(case,mf,"no stored design",flush=True); continue
    t=time.time(); b,S,pr,Z=setup(case,mf,1); s=1/(2*np.pi); f0=lambda x:np.abs(readings(b.gj(x,S,pr)[0],pr,case)).max(); u=f0(0*x); c0=np.exp(x.max())
    for rep in range(6):
        y,r=optimise(b,S,pr,Z,x,G0s=s,D=.4,its=40,mu=30.); y=y-y.min()
        if f0(y)/u>1e-8 or y.max()>x.max()-.003: break
        x=y; np.savetxt(fn,x,fmt="%.7f")
        if time.time()-t>150: break
    rng=np.random.default_rng(5); q=[np.median([f0(x+np.log1p(rng.uniform(-e,e,b.nb)))/u for _ in range(30)]) for e in (.05,.1)]
    print("%s mesh %d: C %.1f -> %.1f, largest reading/uniform %.1e, at min %.2f at max %.2f; every block changed at random by up to 5, 10 per cent: %.3f, %.3f; %.0f s %.0f MB"%(case,mf,c0,np.exp(x.max()),f0(x)/u,(x<.02).mean(),(x>x.max()-.02).mean(),*q,time.time()-t,peak()),flush=True)

# Finds a dual field (grid optimisation, gridfield.solve), rounds it to 6 decimals, shrinks it a little and keeps the largest Lambda that ballcheck.prove accepts. Output: FOLDER/cert_KIND_H.json
import sys,os,json,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, resource, gridfield, ballcheck
out=sys.argv[1]
for a in sys.argv[2:]:
    t=time.time();kind,H,D,n=a.split(':');H=float(H);D=int(D);c,y=gridfield.solve(kind,H,D,int(n));u=np.linspace(0,1,400);B0=gridfield.gB(kind,H,*[u[1:-1,None]]*2,*[u[None,1:-1]]*2).min();best=(0,None,0);last=''
    for th in (.998,.996,.993,.99,.985,.98,.97):
        k=np.round(c*th,6).tolist();top=np.sqrt(th*y*y+(1-th)*B0)
        for dl in (.001,.003,.006,.012,.025):
            La=float(np.floor(1000*(top-dl))/1000)
            if La<=best[0]: break
            ok,m,why=ballcheck.prove(dict(kind=kind,H=H),k,La)
            if ok: best=(La,k,m,th);break
            last=why
            if 'inequality A' in why: break
    if best[1]: json.dump(dict(kind=kind,H=H,D=D,Lambda=best[0],c=best[1]),open('%s/cert_%s_%g.json'%(out,kind,H),'w'))
    print('%s H %g degree %d: grid %.4f, PROVED %.3f, cells %s, shrink %s, %.0f s, peak MB %.0f, last refusal: %s'%(kind,H,D,y,best[0],best[2],best[3:] ,time.time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,last),flush=True)

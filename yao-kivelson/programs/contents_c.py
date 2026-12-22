"""Program C: energies of ALL side-3 contents by a method different from programs A and B: chord bound (convexity of the trace norm).
For h(t)=H0+e^{it}V+h.c. and t in a grid cell of width d: avg_t Tr|h(t)| <= grid average + (tan(d/2)/(d/2)-1) ||V+V*||_1   (rigorous, second order).
Lower bound (Jensen): avg_t Tr|h(t)| >= midpoint average - (1-sin(d/2)/(d/2)) ||V+V*||_1."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import os, json, numpy as np, math, pickle, sys, time; from concurrent.futures import ThreadPoolExecutor; from common_c import *; H=os.path.dirname(os.path.abspath(__file__))
def classes():
    C={}
    for ch in itertools.product((1,-1),repeat=9):
        for v in (1,-1): C.setdefault(canon(ch,v),0); C[canon(ch,v)]+=1
    return C
def e0star(x,N=400):
    T=Torus(1,0,1); H=T.star(np.ones((1,2)),np.ones((1,3)),x); t=(np.arange(N)+.5)*2*math.pi/N; s=float(np.mean([np.abs(np.linalg.eigvalsh(bloch(H,t,y))).sum(1).mean() for y in t])); d=2*math.pi/N
    return -s/8, -(s-2*(1-math.sin(d/2)/(d/2))*4*x)/8          # value; rigorous upper bound of e_0 (per triangle)
T=Torus(9,3,3)
def eps(ch,v,x,N1,N2,e0,e0u):
    chi,vv=folded(ch,v,T); sb=T.gauge(chi,vv); assert sb is not None and (T.flux(chi,sb)==vv).all(); H=T.star(chi,sb,x)
    assert all(abs(m)<=1 and abs(n)<=1 for m,n in H); n1=sum(np.count_nonzero(np.triu(B+B.conj().T)) for (m,n),B in H.items() if m==1); n2=sum(np.count_nonzero(np.triu(B+B.conj().T)) for (m,n),B in H.items() if n==1)
    t1=(np.arange(N1)+.5)*2*math.pi/N1; t2=(np.arange(N2)+.5)*2*math.pi/N2; t2=t2[:(N2+1)//2]; w=np.full(len(t2),2./N2); 
    if N2%2: w[-1]=1./N2
    s=0
    for y,ww in zip(t2,w): s+=ww*np.mean([np.abs(np.linalg.eigvalsh(bloch(H,z,y))).sum() for z in t1.reshape(-1,1)])
    d1,d2=2*math.pi/N1,2*math.pi/N2; up=s+4*x*(n1*(math.tan(d1/2)/(d1/2)-1)+n2*(math.tan(d2/2)/(d2/2)-1))
    return 9*(-s/216-e0),9*(-up/216-e0u),n1,n2
if __name__=="__main__":
    t0=time.time(); e0,e0u=e0star(1.); print("e_0 =",e0," upper bound",e0u,flush=True); C=classes(); print(len(C),"classes, total",sum(C.values()))
    keys=sorted(C); f=lambda k:(k,eps(k[:9],k[9],1.,24,40,e0,e0u)); res={}
    print("uniform content (must be <=0 as a lower bound, ~0 as a value):",f((1,)*9+(1,))[1])
    ck=H+'/data/contents_c.jsonl'                       # checkpoint: one line per class, a restart continues
    for l in (open(ck) if os.path.exists(ck) else ()): k,r=json.loads(l); res[tuple(k)]=r
    for k in keys:
        if k not in res: res[k]=[float(z) for z in f(k)[1]]; open(ck,'a').write(json.dumps([list(k),res[k]])+chr(10))
    import weights_2 as RW, io, contextlib
    with contextlib.redirect_stdout(io.StringIO()): WW,LS=RW.build(True)
    U=(1,)*9+(1,); nd=lambda k:sum(k[a]!=k[b] for a,b in INNER); nv=lambda k:int(k[9]<0)
    for nm,j in (("values",0),("certified, coarse grid",1)):
        r=max((WW[k]/res[k][j] if res[k][j]>0 else 1e9,k) for k in keys if k!=U); c=min((res[k][j]/(4.5*nv(k)+1.5*nd(k)),k) for k in keys if k!=U); print("RESULT %s: L_1=max W/eps=%.1f at %s; c_1=%.5f at %s"%(nm,*r,*c))
    fine={}; order=sorted((k for k in keys if k!=U),key=lambda k:-WW[k]/res[k][0])[:9]+sorted((k for k in keys if k!=U),key=lambda k:res[k][0]/(4.5*nv(k)+1.5*nd(k)))[:7]
    ck=H+'/data/contents_c_fine.jsonl'
    for l in (open(ck) if os.path.exists(ck) else ()): k,r=json.loads(l); fine[tuple(k)]=r
    for k in order:
        if k not in fine: fine[k]=[float(z) for z in eps(k[:9],k[9],1.,48,80,e0,e0u)]; open(ck,'a').write(json.dumps([list(k),fine[k]])+chr(10))
    A={canon(json.loads(k)[:9],json.loads(k)[9]):v[2] for k,v in json.load(open(H+'/data/contents_a.json')).items()}; B={canon(json.loads(k)[:9],json.loads(k)[9]):v[2] for k,v in json.load(open(H+'/data/contents_b.json')).items()}
    print("classes of programs A and B:",len(A),len(B),"; value minus their lower bounds: min A %.5f, min B %.5f (must be >=0)"%(min(res[k][0]-A[k] for k in keys),min(res[k][0]-B[k] for k in keys)),"; max A %.4f max B %.4f"%(max(res[k][0]-A[k] for k in keys),max(res[k][0]-B[k] for k in keys)))
    for k in fine: print("  content",k,"n_v=%d n_d=%d  value %.5f  certified >= %.5f | A %.5f B %.5f | W=%.3f W/eps_cert=%.1f eps_cert/weight=%.5f"%(nv(k),nd(k),fine[k][0],fine[k][1],A[k],B[k],WW[k],WW[k]/fine[k][1],fine[k][1]/(4.5*nv(k)+1.5*nd(k))))
    best={k:max(res[k][1],fine.get(k,[0,-9])[1]) for k in keys if k!=U}
    print("RESULT all 120 classes, certified numbers of program C: L_1 <= %.1f, c_1 >= %.5f"%(max(WW[k]/best[k] if best[k]>0 else 1e9 for k in best),min(best[k]/(4.5*nv(k)+1.5*nd(k)) for k in best)),"; done %.0f s"%(time.time()-t0))

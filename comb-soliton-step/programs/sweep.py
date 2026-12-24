# Program 1, sweep in zeta. usage: sweep.py NAME START END HMAX HMIN  (dyadic numbers); signs of the critical pair are certified in every patch.
import sys, os, json, time, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import step as S
def guess(z):
    N,n=S.N,S.n; ph=2*np.pi*np.arange(4*N+4)/(4*N+4); p=np.where(ph>np.pi,ph-2*np.pi,ph)
    zz=float(__import__('os').environ.get('ZG','6')); r=np.roots([1,-2*zz,1+zz*zz,-S.f**2]); r=min(x.real for x in r if abs(x.imag)<1e-9); bg=S.f/(1+1j*(zz-r))
    th=np.arccos(np.sqrt(8*zz)/(np.pi*S.f)); u=(np.fft.fft(bg+np.sqrt(2*zz)*np.exp(1j*th)/np.cosh(p*np.sqrt(zz/S.d)))/(4*N+4))[:n]
    u=S.newton(u,zz)[0]; m=max(1,int(np.ceil(abs(z-zz)/(0.1 if zz<10 else .25))))
    pu=u
    for i in range(1,m+1): q=S.newton(2*u-pu,zz+(z-zz)*i/m)[0]; pu,u=u,q
    return u
def main():
    name,a,b,hm,hn=sys.argv[1],*[float(x) for x in sys.argv[2:6]]
    for x in (a,b,hm,hn): assert x*2**30==int(x*2**30)
    u=guess(a); cur=a; h=hm; hold=0; prev=None; t0=time.time(); k=0; store=[]; log=open('logs/sweep_%s.jsonl'%name,'w'); wm=9; 
    while cur<b:
        h=min(h,b-cur); o=None
        while h>=hn:
            z0=cur+h; ug=u if prev is None else S.polyeval(prev['U'],prev['h']+h)
            o=S.patch(z0,ug,[h])
            if o is not None:
                cr=o['even']['crit']; s=1
                if cr:
                    lo=min(c[0]-h*abs(c[2])-c[3] for c in cr); hi=max(c[0]+h*abs(c[2])+c[3] for c in cr); s=-1 if hi<0 else (1 if lo>0 else 0)
                    if s==1 and len(cr)!=2: s=0
                else: s=-1
                o['sign']=s
                if prev is not None:
                    gap=2*S.l1(S.polyeval(prev['U'],prev['h'])-S.polyeval(o['U'],-h))*(1+1e-9)+1e-13+prev['r']; o['glue']=gap
                    if gap>o['R']: s=0
                if s!=0: break
            o=None; h/=2; hold=6
        if o is None: print('STOP at',cur,'h below',hn,flush=True); break
        U=o['U']; rec={q:v for q,v in o.items() if q!='U'}; log.write(json.dumps(rec,default=float)+'\n'); log.flush()
        store.append((o['z0'],o['h'],o['r'],np.array(U))); prev=o; cur=o['z0']+h; k+=1; wm=min(wm,1)
        hold-=1; h=min(hm,2*h if hold<=0 else h)
        if k%60==0: print(k,'z=%.6f h=%.2e r=%.1e nA=%.1f %.0fs'%(cur,o['h'],o['r'],o['nA'],time.time()-t0),flush=True); S.guard()
    thin=os.environ.get('THIN')=='1'
    if thin: store=[x for i,x in enumerate(store) if i%16==0 or i==len(store)-1]
    np.savez_compressed('data/sweep_%s.npz'%name,z0=[x[0] for x in store],h=[x[1] for x in store],r=[x[2] for x in store],U=np.array([x[3] for x in store]),N=S.N,d=S.d,f=S.f)
    R=[json.loads(l) for l in open('logs/sweep_%s.jsonl'%name)]
    st=[x for x in R if x['sign']<0]
    print('RESULT sweep',name,'patches',len(R),'covered [%.9f,%.9f]'%(R[0]['z0']-R[0]['h'],R[-1]['z0']+R[-1]['h']),'signs',sorted(set(x['sign'] for x in R)),'max r %.2e'%max(x['r'] for x in R),'max glue/R %.2e'%max([x['glue']/x['R'] for x in R if 'glue' in x]+[0]),'odd c min',min(x['odd']['c'] for x in R),'rate', (min(-x['even']['up'] for x in st) if st else None),'complete' if cur>=b else 'INCOMPLETE','%.0fs MB %.0f'%(time.time()-t0,__import__('resource').getrusage(0).ru_maxrss/1e6))
if __name__=="__main__": main()

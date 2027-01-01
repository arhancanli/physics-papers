# second-S: whole chain for one mirror symmetric window: value of Lemma 1, candidate with slack, certificate with rounding bounds.
# tp.py KIND:ROWS nA PROCS TARGETS      f = 1 - (1-t_minus)/(1+t_plus); TARGETS = list, a number > 0 is a bound for f, -x means value of the method times (1+x)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from red import *
import cert
def fval(tp,tm): return 1-(1-tm)/(1+tp)
def main():
    k,rw=sys.argv[1].split(':'); hx=None if rw=='3' else rows_patch(int(rw)); nA=int(sys.argv[2]); pr=int(sys.argv[3]); targets=[float(x) for x in sys.argv[4].split(',')]; OUT=os.environ.get('OUTD','.'); T0=time.time(); env=lambda a,b: float(os.environ.get(a,b))
    os.makedirs(OUT,exist_ok=True); P=lambda *a,**b: print(*a,**dict(b,flush=True)); nm='%s/%s_%s'%(OUT,k,rw)
    H=Red(k,hx,nA,pr,log=P); Ls={}; t={}
    T1=time.time(); H.prepare(np.eye(6**H.nl)); T2=time.time(); H.ap({j:np.eye(H.d[j],dtype=H.dt) for j in H.js}); P('  preparation of one map %.1fs, one application %.1fs'%(T2-T1,time.time()-T2)); H.its=max(8,min(25,int(env('VBUD','1e9')/4/max(time.time()-T2,1e-3)))); H.V=None
    P('  size: %.1f GB of words, %.2e operations for one application of the map'%(sum(x.nbytes for x in H.A.values())/1e9,sum(2.*H.d[a[2]]*H.d[a[3]]*(H.d[a[2]]+H.d[a[3]]) for a in H.A)))
    for sg in (1,-1):
        H.P=None; L=Lemma1(H,sg); f=nm+'_%+d.val'%sg
        if os.path.exists(f): c=np.load(f,allow_pickle=False); L.G,L.x=list(c['G']),c['x']; L.G=L.G[:len(L.x)]
        t[sg]=L.value(env('TP','.05') if sg>0 else env('TM','0'),int(env('ROUNDS','9')),env('GAP','3e-5'),P,budget=env('VBUD','1e9'),save=f); Ls[sg]=L; P('VALUE %s sign %+d method needs t >= %.6f (rest %.1e)  %.0fs'%(sys.argv[1],sg,t[sg],L.lam,time.time()-T0))
    f0=fval(t[1],t[-1]); P('VALUE %s E/T in [%.6f, %.6f], f of the method %.6f'%(sys.argv[1],-t[-1],t[1],f0)); best=None; saved=set()
    for tg in targets:
        if tg<=0: tg=f0*(1-tg)
        if f0>=tg: P('SKIP %s target %.6f is below the value of the method %.6f'%(sys.argv[1],tg,f0)); continue
        if best is not None and (tg>=best or time.time()-T0>env('LAST','1e9')): P('SKIP target %.6f'%tg); continue
        s_=so.brentq(lambda x: fval(t[1]+x,t[-1]+x)-tg,0,.5); ok={}; te={sg:math.floor((t[sg]+s_)*1e6)/1e6 for sg in t}
        for sg in (1,-1):
            c,W=Ls[sg].candidate(te[sg]); P(' target f %.6f sign %+d: t = %.6f, slack %.6f  %.0fs'%(tg,sg,te[sg],te[sg]-t[sg],time.time()-T0)); Z,top=H.solve(W,its=int(env('CGIT','80')),log=P)
            if (sg,'Z') not in saved: saved.add((sg,'Z')); np.savez(nm+'_%+d_%.4f.cand.npz'%(sg,tg),t=te[sg],sgn=sg,mu=c['mu'],v=c['v'],l=c['l'],q=c['q'],**{'Z%d'%j:x[np.tril_indices(len(x))].astype(np.float32) for j,x in Z.items()}); H.V=None
            ok[sg]=cert.check(H.W,c,lambda m: H.zsector(Z,m),H.pool,log=P,stop=True)
            if ok[sg]: P('BOUND %s %sE/T <= %.6f CERTIFIED; with the value of the method (not certified) at the other end f = %.6f  %.0fs'%(sys.argv[1],'' if sg>0 else '-',te[sg],fval(te[sg],t[-1]) if sg>0 else fval(t[1],te[sg]),time.time()-T0))
            nme='TRUE_%s'%('P' if sg>0 else 'M')
            if nme in os.environ and ok[sg]:                    # a false statement: t below a Rayleigh quotient must be refused
                tr=float(os.environ[nme])-1e-4; bad=cert.small(dict(c,t=tr),H.nl)[0]; c3,W3=Ls[sg].candidate(tr); Z3,_=H.solve(W3,its=30); H.V=None; b2=cert.check(H.W,c3,lambda m:H.zsector(Z3,m),H.pool,log=lambda *a,**b:None)
                P('CONTROL sign %+d t %.6f (false, below a Rayleigh quotient): same M, l accepted: %s; own candidate accepted: %s'%(sg,tr,bad,b2)); ok[sg]&=not bad and not b2
            if not ok[sg]: break
        done=len(ok)==2 and all(ok.values()); f1=fval(te[1],te[-1]); best=f1 if done else best
        P('RESULT %s f <= %.6f %s  (t_plus %.6f t_minus %.6f, value of the method %.6f)  %.0fs %.0fMB'%(sys.argv[1],f1,'CERTIFIED' if done else 'NOT certified',te[1],te[-1],f0,time.time()-T0,rss()))
    P('RESULT END %s best certified f %s'%(sys.argv[1],'none' if best is None else '<= %.6f CERTIFIED'%best))
if __name__=='__main__': main()

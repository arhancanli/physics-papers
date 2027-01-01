"""Window S (one half; the other half is its mirror image) for ONE sign: value of the bound for E/T, then a certificate matrix Y with -D(Y) = 1 (conjugate gradients), with checkpoints that survive a time limit.
 E T^-1 >= -t (SGN=1) or <= t (SGN=-1).  usage: s20c.py ROWS BONDS OUTDIR
 env SGN, R, START (npz with the Gram matrices of a smaller patch, same number of bonds, keys 0__SGN_Gk and ID_k), GS (npz with Gram matrices of this patch, keys Gk), IDF (npz with the Gram matrix of the identity of this patch), CK (checkpoint of the conjugate gradients),
 ROUNDS, ITS, TOLR (stop the rounds when upper - t is below), T1 (fixed t for the certificate, no rounds), DL (margin added to the upper bound), RTOL (residual at which the solution is accepted), BUDGET (seconds; the program stops by itself), HALFP=1, OPCH, TH"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gate; from big import *; from cells import window; from mkcert import words; from bigasym import rowsof
E=os.environ.get; BUD=float(E('BUDGET','39000')); now=lambda:time.time()-T0
dot=lambda x,y:sum((j+1)*float((x[j]*y[j]).sum(dtype=float)) for j in x)
def save(fn,**a): np.savez(fn+'.tmp.npz',**a); os.replace(fn+'.tmp.npz',fn)
class App:
    def __init__(s,o,M,l,kt):
        s.o=o; s.V={}; s.n=0; s.sec=0.
        for k,m in M.items(): e,U=np.linalg.eigh((m+m.T)/2); ke=e>max(1e-12,kt*e[-1]); s.V[k]=(U[:,ke]*np.sqrt(e[ke])).T.astype(F4)
        s.L={j:np.tensordot(l.astype(F4),o.st[0][j,j].astype(F4),1) for j in o.mul}; s.L={j:(x+x.T)/2 for j,x in s.L.items()}
    def __call__(s,Y): t=time.time(); Z=s.o.app(s.V,s.L,Y); s.n+=1; s.sec=time.time()-t; return Z
def topv(D,Y,its,tol):
    """largest eigenvalue of D from below, the residual after every step (an eigenvalue lies within the residual of the value)"""
    n=1/sqrt(dot(Y,Y)); x={j:F4(n)*y for j,y in Y.items()}; Ax=D(x); P=None; old=9.; th=dot(x,Ax); lg('     start',"%.6f"%th,'one application %.2f s'%D.sec)
    for q in range(its):
        r={j:Ax[j]-F4(th)*x[j] for j in x}; nr=sqrt(dot(r,r)); r={j:v/F4(nr+1e-30) for j,v in r.items()}; Ar=D(r); W,AW=[x,r],[Ax,Ar]
        if P is not None: W.append(P[0]); AW.append(P[1])
        G1=np.array([[dot(v,w) for w in W] for v in W]); G2=np.array([[dot(v,w) for w in AW] for v in W]); e,U=np.linalg.eigh(G1); ke=e>1e-6; B=U[:,ke]/np.sqrt(e[ke]); la,Yy=np.linalg.eigh(B.T@(G2+G2.T)@B/2); c=B@Yy[:,-1]; c0=c.copy(); c0[0]=0; sc=np.linalg.norm(c0)+1e-30
        lin=lambda c,W:{j:sum(F4(a)*v[j] for a,v in zip(c,W)) for j in W[0]}
        P=(lin(c0/sc,W),lin(c0/sc,AW)); x,Ax=lin(c,W),lin(c,AW); th=float(la[-1]); lg('     step',q+1,'%.6f'%th,'residual before the step %.2g'%nr)
        if abs(th-old)<tol: break
        old=th
        if now()+1.5*D.sec>BUD: lg('     stopped by the time budget'); break
    return th,x,Ax
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; g=int(sys.argv[2]); OUT=sys.argv[3]; sg=int(E('SGN')); nm='p' if sg==1 else 'm'; rc=float(E('R','1.046875')); tag=OUT+'/s%s_%s'%(sys.argv[1],nm); RT=float(E('RTOL','.4'))
    U,L,cut,bonds=window(ns,g,'S'); H=Half(U,cut,bonds,rc); lg('S rows',sys.argv[1],'bonds',g,'legs of a half',H.n,'sign',sg,'rc',rc); o=Lean(H,[rc]*g,g); CT,CE=forms(o,0); names=o.names; i0=o.idx[0][('N'*g,0)]; eye={j:np.eye(n,dtype=F4) for j,n in o.mul.items()}; lg('entries of one matrix %.3g'%sum(n*n for n in o.mul.values()))
    def root(G):
        a,b=-.6,3.
        for _ in range(44): t=(a+b)/2; a,b=(a,t) if bestsym(G,{k:t*CT[k]+sg*CE[k] for k in CT},o.Pi,i0)[0]<=0 else (t,b)
        return b
    ck=np.load(E('CK')) if E('CK') else None; x=Dx=None
    if ck is not None: t1=float(ck['t1']); M={k:ck['M%d'%k] for k in names}; l=ck['l']; up=float(ck['up']); lg('goes on from the checkpoint: step',int(ck['it']),'t used %.5f'%t1,'upper %.5f'%up)
    else:
        if E('IDF'): z=np.load(E('IDF')); GI={k:z['ID_%d'%k] for k in names}
        else: GI=o.gram(eye); save(OUT+'/id%s.npz'%sys.argv[1],**{'ID_%d'%k:v for k,v in GI.items()}); lg('Gram matrix of the identity')
        if E('GS'): z=np.load(E('GS')); G={k:z['G%d'%k] for k in names}; lg('start: Gram matrices of this patch')
        elif E('START'):
            z=np.load(E('START')); G={}
            for k in names: q=np.sqrt(np.diag(GI[k])/np.diag(z['ID_%d'%k])); G[k]=.92*np.outer(q,q)*z['0__%d_G%d'%(sg,k)]+.08*GI[k]
            lg('start: Gram matrices of the smaller patch')
        else: G=GI
        up=9.; keep=G; Y=eye; R=int(E('ROUNDS','3'))
        if 'T1' in os.environ: up=float(E('T1')); R=0
        for r in range(R):
            t=root(G); _,M,l=bestsym(G,{k:t*CT[k]+sg*CE[k] for k in CT},o.Pi,i0); D=App(o,M,l,KT); lam,Y,AY=topv(D,Y,int(E('ITS','4')),1e-4); u=t+max(lam,0)/.7
            if u<up: up=u; keep=G; x,Dx=Y,None; save(tag+'_best.npz',t=t,lam=lam,up=up,l=l,**{'M%d'%k:m for k,m in M.items()},**{'G%d'%k:m for k,m in G.items()})
            lg('  round',r,'t %.5f'%t,'top %.6f'%lam,'upper about %.5f'%u); print('VALUE rows',sys.argv[1],'sign',sg,'E/T','>= %.5f'%-up if sg==1 else '<= %.5f'%up,'(floating point)',flush=True)
            if max(lam,0)/.7<float(E('TOLR','.0012')) or r==R-1: break
            if now()+24*D.sec>BUD: lg('  no time for another round'); break
            w=max(.2,1./(r+2)); gg=o.gram(Y); G={k:(1-w)*G[k]+w*gg[k] for k in G}
        if E('CERT','1')!='1': print('END s20c value only',flush=True); sys.exit(0)
        t1=up+(0 if 'T1' in os.environ else float(E('DL','.0012')))
    eps=float(E('EPS','2e-5'))
    def matrices(t1):
        mixd={k:.98*keep[k]+.02*GI[k] for k in keep}; _,M,l=bestsym(mixd,{k:t1*CT[k]+sg*CE[k] for k in CT},o.Pi,i0); return {k:(m+m.T)/2+eps*np.eye(len(m))*max(1.,np.trace(m)/len(m)) for k,m in M.items()},l
    if ck is None: M,l=matrices(t1)
    else: GI={k:ck['I%d'%k] for k in names}; keep={k:ck['K%d'%k] for k in names}
    # -D(Y) = 1
    D=App(o,M,l,0.); neg=lambda Y:{j:-v for j,v in D(Y).items()}
    if ck is not None: Y,r,p={},{},{}; [(Y.__setitem__(j,ck['Y%d'%j]),r.__setitem__(j,ck['r%d'%j]),p.__setitem__(j,ck['p%d'%j])) for j in o.mul]; rr=float(ck['rr']); it=int(ck['it']); ck.close()
    else:
        it=0
        if x is not None:                       # start: multiple of the vector of the largest eigenvalue (it is the slow part of the solution)
            q=neg(x); a=sum((j+1)*float(np.trace(x[j])) for j in x)/dot(x,q); lg('  start vector: <x,-Dx> %.3g'%dot(x,q),'factor %.3g'%a)
            if a>0: Y={j:F4(a)*v for j,v in x.items()}; r={j:eye[j]-F4(a)*q[j] for j in x}
            else: Y={j:np.zeros((n,n),F4) for j,n in o.mul.items()}; r=dict(eye)
            x=None
        else: Y={j:np.zeros((n,n),F4) for j,n in o.mul.items()}; r=dict(eye)
        p={j:v.copy() for j,v in r.items()}; rr=dot(r,r)
    done=False; last=0; keepck=lambda:save(tag+'_ck.npz',t1=t1,up=up,l=l,rr=rr,it=it,**{'I%d'%k:m for k,m in GI.items()},**{'K%d'%k:m for k,m in keep.items()},**{'M%d'%k:m for k,m in M.items()},**{'Y%d'%j:v for j,v in Y.items()},**{'r%d'%j:v for j,v in r.items()},**{'p%d'%j:v for j,v in p.items()}); tries=0; EVERY=int(E('CKEVERY','2')); ITM=int(E('CGIT','80')); bad=False
    while it<ITM:
        if now()+1.15*D.sec+90>BUD: lg('  stopped by the time budget at step',it); break
        q=neg(p); d=dot(p,q)
        if d<=0:                                # t too small: larger t, start again from a multiple of the present solution
            tries+=1; lg('  NOT negative definite at t %.5f (step %d)'%(t1,it+1))
            if tries>4: bad=True; print('RESULT s20c NOT negative definite at t %.5f: larger margin needed'%t1,flush=True); break
            t1+=float(E('DL','.0012'))*tries; M,l=matrices(t1); D=App(o,M,l,0.); q=neg(Y); a=sum((j+1)*float(np.trace(Y[j])) for j in Y)/dot(Y,q); lg('  again with t %.5f, factor %.3g'%(t1,a))
            for j in Y:
                if a>0: Y[j]=F4(a)*Y[j]; r[j]=eye[j]-F4(a)*q[j]
                else: Y[j]=0*Y[j]; r[j]=eye[j].copy()
                p[j]=r[j].copy()
            rr=dot(r,r); continue
        a=rr/d
        for j in Y: Y[j]=Y[j]+F4(a)*p[j]; r[j]=r[j]-F4(a)*q[j]
        del q; n=dot(r,r); fr=max(float(np.linalg.norm(v)) for v in r.values()); it+=1; lg('   cg',it,'largest residual (Frobenius of a block) %.3g'%fr,'app %.0f s'%D.sec)
        if fr<RT: done=True; break
        for j in p: p[j]=r[j]+F4(n/rr)*p[j]
        rr=n
        if it%EVERY==0: keepck()
    if done:
        irr={k:[] for k in names}; W=words(g)
        for k in names:
            for typ,al in names[k]: d=[d for kk,d in irreps(typ) if kk==k][al]; irr[k].append({q:np.array([sum([a for a,w in v if ''.join(w)==ww]) for ww in W],float) for q,v in d.items()})
        out={'rc':rc,'g':g,'m':BLOCK,'k0':0,'rows':sys.argv[1],'window':'S','t'+nm:t1}; ML={k:o.Pi[k]@m@o.Pi[k].T for k,m in M.items()}; out['VU'+nm]=rowsof(M,irr); out['VL'+nm]=rowsof(ML,irr); lin=lambda l:sum(l[i]*irr[0][i][0] for i in range(len(l))); out['lU'+nm]=lin(l); out['lL'+nm]=lin(o.Pi[0]@l)
        for j in o.mul: w=o.W[j].astype(float); z=(w@((Y[j]+Y[j].T)/2).astype(float))@w.T; out['rU%s_%d'%(nm,j)]=((z+z.T)/2).astype(F4)
        np.savez(tag+'_Y.npz',**out); [os.remove(tag+'_ck.npz') for _ in (0,) if os.path.exists(tag+'_ck.npz')]; print('RESULT s20c CANDIDATE rows',sys.argv[1],'sign',sg,'t used %.5f'%t1,'(value about %.5f)'%up,'steps',it,'residual %.2g'%fr,'t %.0f rss %d'%(now(),rs()),flush=True)
    elif not bad:
        if it: keepck()
        print('RESULT s20c CHECKPOINT rows',sys.argv[1],'sign',sg,'t used %.5f'%t1,'(value about %.5f)'%up,'steps',it,'t %.0f rss %d'%(now(),rs()),flush=True)

"""Search and candidate file for windows with two DIFFERENT halves when one half has 10 legs (memory-lean operators of big.py for each half; exact sign table; free sign of t). Same format as mkcert.py: check with two.py (any size) and verify1.py (up to 9 legs a half).
usage: bigasym.py ROWS BONDS WINDOW OUTFILE   env K0, BLOCK, R (weight), ROUNDS, ITS, FAC, HALFP=1 (half precision store), TH, SIGNS, SAVE (folder for the state after every round), LOAD=1 (go on from it)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gate; from big import *; from cells import window; from mkcert import words,szbasis; from rvb import best,forms
def solve(o,M,l,itm):
    """-D(Y) = 1 by conjugate gradients"""
    V={}
    for k,m in M.items(): e,U=np.linalg.eigh((m+m.T)/2); ke=e>0; V[k]=(U[:,ke]*np.sqrt(e[ke])).T.astype(F4)
    Lj={j:np.tensordot(l.astype(F4),o.st[0][j,j].astype(F4),1) for j in o.mul}; Lj={j:(x+x.T)/2 for j,x in Lj.items()}; m=lambda Y:{j:-x for j,x in o.app(V,Lj,Y).items()}
    dot=lambda x,y:sum((j+1)*float((x[j]*y[j]).sum(dtype=float)) for j in x); lin=lambda a,x,b,y:{j:F4(a)*x[j]+F4(b)*y[j] for j in x}; one={j:np.eye(n,dtype=F4) for j,n in o.mul.items()}; Y={j:np.zeros((n,n),F4) for j,n in o.mul.items()}; r=one; p=r; rr=dot(r,r); fr=9.
    for i in range(itm):
        q=m(p); d=dot(p,q); assert d>0,'not negative definite'; a=rr/d; Y=lin(1,Y,a,p); r=lin(1,r,-a,q); n=dot(r,r); fr=max(float(np.linalg.norm(x)) for x in r.values())
        if i%5==4: lg('   cg',i+1,'residual (Frobenius of a block) %.3g'%fr)
        if fr<float(os.environ.get('CGTOL','.08')): break
        p=lin(1,r,n/rr,p); rr=n
    assert fr<.9,'not negative definite: residual'; return {j:(y+y.T)/2 for j,y in Y.items()},fr,i+1
def rowsof(M,irr):
    V=[]
    for k,m in M.items():
        e,Q=np.linalg.eigh((m+m.T)/2)
        for r in range(len(e)):
            if e[r]>0:
                for q in irr[k][0]: V.append(sqrt(e[r])*sum(Q[i,r]*irr[k][i][q] for i in range(len(e))))
    return np.array(V)
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; g=int(sys.argv[2]); nm=sys.argv[3]; rc=float(os.environ.get('R','1.046875')); U,L,cut,bonds=window(ns,g,nm); W=words(g); hU,hL=Half(U,cut,bonds,rc),Half(L,cut,bonds,rc); lg('halves: legs',hU.n,hL.n,'bonds',g,'rc',rc,'window',nm); hp=os.environ.get('HALFP')
    os.environ['HALFP']='0'; small=min(hU.n,hL.n); O=[]
    for h in (hU,hL): os.environ['HALFP']='1' if hp=='1' and h.n>=int(os.environ.get('HPN','9')) else '0'; O.append(Lean(h,[rc]*g,g))
    oU,oL=O; CT,CE=forms(oU,0); names=oU.names; i0=oU.idx[0][('N'*g,0)]; eye=lambda o:{j:np.eye(n,dtype=F4) for j,n in o.mul.items()}; G0=[o.gram(eye(o)) for o in O]; lg('first Gram matrices'); SV=os.environ.get('SAVE'); its=int(os.environ.get('ITS','6'))
    irr={k:[] for k in names}
    for k in names:
        for typ,al in names[k]: d=[d for kk,d in irreps(typ) if kk==k][al]; irr[k].append({q:np.array([sum([a for a,w in x if ''.join(w)==ww]) for ww in W],float) for q,x in d.items()})
    out={'rc':rc,'g':g,'m':BLOCK,'k0':int(os.environ.get('K0','0')),'rows':sys.argv[1],'window':nm}; secs=[]
    for sg,name in ((1,'p'),(-1,'m')):
        if str(sg) not in os.environ.get('SIGNS','1,-1').split(','): continue
        G=G0; Y=[eye(oU),eye(oL)]; up=9.; keep=None; r0=0;  fn='%s/st_%s_%s.npz'%(SV,nm,name) if SV else None
        if 'WARM' in os.environ:
            z=np.load(os.environ['WARM']%name); G=[]
            for a_,g0 in enumerate(G0):
                H_={}
                for k in names: q=np.sqrt(np.diag(g0[k])/np.maximum(np.diag(z['G%d_%d'%(a_,k)]),1e-30)); q=np.minimum(q,q.min()*50+1e-30) if False else q; x=z['G%d_%d'%(a_,k)]; e=np.sqrt(np.diag(x)); H_[k]=.9*(np.outer(np.sqrt(np.diag(g0[k])),np.sqrt(np.diag(g0[k])))*(x/np.outer(e,e)))+.1*g0[k]
                G.append(H_)
            lg('warm start from',os.environ['WARM']%name)
        if fn and os.environ.get('LOAD')=='1' and os.path.exists(fn): z=np.load(fn); G=[{k:z['G%d_%d'%(a,k)] for k in names} for a in (0,1)]; up=float(z['up']); r0=int(z['r'])+1; lg('goes on after round',r0-1); keep=G
        if 'FROM' in os.environ:       # 30 Dec 2026: start from the Gram matrices of another window with the same bonds, every operator rescaled by its size at the identity (I0_k, I1_k in the file)
            z=np.load(os.environ['FROM']%name); r0=int(os.environ.get('R0','4')); G=[]
            for a_ in (0,1): H_={}; G.append(H_); [H_.__setitem__(k,.92*np.outer(q,q)*z['G%d_%d'%(a_,k)]+.08*G0[a_][k]) for k in names for q in [np.sqrt(np.diag(G0[a_][k])/np.diag(z['I%d_%d'%(a_,k)]))]]
            lg('start: Gram matrices of',os.environ['FROM']%name)
        def troot(G):
            a,b=-.5,3.
            for _ in range(40):
                t=(a+b)/2; a,b=(a,t) if best(G[0],G[1],{k:t*CT[k]+sg*CE[k] for k in CT},i0)[0]<=0 else (t,b)
            return b
        for r in range(r0,int(os.environ.get('ROUNDS','12'))):
            t=troot(G); _,MU,ML,lU,lL=best(G[0],G[1],{k:t*CT[k]+sg*CE[k] for k in CT},i0); a,Y[0],n1=top(oU,MU,lU,Y[0],its,2e-3*max(abs(t),.01)); b,Y[1],n2=top(oL,ML,lL,Y[1],its,2e-3*max(abs(t),.01)); lam=max(a,b); u=t+max(lam,0)/.7
            if u<up: up=u; keep=G
            lg('  sign',sg,'round',r,'t(lower for the method) %.5f'%t,'top %.6f %.6f'%(a,b),'upper about %.5f'%u,'Kraus',n1,n2)
            if lam<.01*max(abs(t),1e-3): break
            w=max(.12,1./(r+2)); G=[{k:(1-w)*x[k]+w*y[k] for k in x} for x,y in zip(G,[o.gram(v) for o,v in zip(O,Y)])]
            if fn: np.savez(fn,up=up,r=r,**{'G%d_%d'%(a_,k):m for a_ in (0,1) for k,m in G[a_].items()})
        lg('PARTIAL sign',sg,'t <= about %.5f'%up); ups=globals().setdefault('UPS',{}); ups[sg]=up
        if len(ups)==2: print('VALUE',sys.argv[1:4],'E/T in [%.5f, %.5f] f about %.5f (floating point)'%(-ups[1],ups[-1],F(ups[1],ups[-1])),flush=True)
        if os.environ.get('CERT')=='0': continue
        FAC=float(os.environ.get('FAC','1.03')); dl=(FAC-1)*max(abs(up),.01); X=float(os.environ.get('MIX','.1')); eps=float(os.environ.get('EPS','2e-5'))
        while True:
            t1=up+dl; mixd=[{k:(1-X)*a[k]+X*b[k] for k in a} for a,b in zip(keep,G0)]; _,MU,ML,lU,lL=best(mixd[0],mixd[1],{k:t1*CT[k]+sg*CE[k] for k in CT},i0)
            try:
                res=[]
                for half,o,M,l in (('U',oU,MU,lU),('L',oL,ML,lL)): M={k:(m+m.T)/2+eps*np.eye(len(m))*max(1.,np.trace(m)/len(m)) for k,m in M.items()}; Y1,fr,it=solve(o,M,l,int(os.environ.get('CGIT','80'))); lg('  sign',sg,half,'t used %.5f'%t1,'cg steps',it,'residual %.3g'%fr); res.append((half,o,M,l,Y1))
                break
            except AssertionError as e:
                if 'not negative' not in str(e): raise
                dl*=1.6; lg('  larger step',dl); assert dl<.2
        for half,o,M,l,Y1 in res:
            out['V'+half+name]=rowsof(M,irr); out['l'+half+name]=sum(l[i]*irr[0][i][0] for i in range(len(l)))
            for j in o.mul: w=o.W[j].astype(float); z=(w@Y1[j].astype(float))@w.T; out['r%s%s_%d'%(half,name,j)]=((z+z.T)/2).astype(F4)      # Z in the basis of highest weights; expand.py makes the blocks of S_z
        out['t'+name]=t1
    if os.environ.get('CERT')=='0': print('END value only',flush=True); sys.exit(0)
    np.savez(sys.argv[4],**out); lg('RESULT bigasym',sys.argv[1:4],'t',out.get('tp'),out.get('tm'),'f if verified %.5f'%F(out['tp'],out['tm']) if 'tp' in out and 'tm' in out else 'one sign')
